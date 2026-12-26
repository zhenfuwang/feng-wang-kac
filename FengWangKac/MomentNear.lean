import FengWangKac.MomentNearBounds

/-!
# Score representation of short-range moment production

After testing each Coulomb column in the two variables separately,
Fubini removes the intermediate column integral. There is no boundary
term at the diagonal or on the transition region of the cutoff.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.MomentGrowth

variable {f : Velocity → ℝ} {G H l L : ℝ}

private theorem measurable_pairing {p : Velocity × Velocity → Velocity} (hp : Continuous p) :
    Measurable (fun x : Velocity × Velocity => ⟪x.1,coulomb (x.1-x.2) (p x)⟫_ℝ) := by
  have hz : Continuous (fun x : Velocity × Velocity => x.1-x.2) :=
    continuous_fst.sub continuous_snd
  have hm : Measurable (fun x : Velocity × Velocity => coulomb (x.1-x.2) (p x)) :=
    hz.norm.measurable.inv.smul (hp.measurable.sub
      (((hz.inner (𝕜 := ℝ) hp).measurable.div (hz.norm.measurable.pow_const 2)).smul hz.measurable))
  exact (continuous_fst.inner (𝕜 := ℝ) continuous_snd :
    Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ)).measurable.comp
      (measurable_fst.prodMk hm)

private theorem integrability (n : ℕ) (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hc : Continuous f) (hg : FluxBounds f G H) :
    Integrable (weighted f (nearDirected n)) (volume.prod volume) ∧
    Integrable (weighted f (nearScore n f)) (volume.prod volume) ∧
    Integrable (weighted f (bridge n f)) (volume.prod volume) := by
  have hG := hg.gradient_nonneg
  have hH := hg.hessian_nonneg
  have hd : Measurable (fun x : Velocity × Velocity => fluxCutoff 2 (x.1-x.2)) :=
    ((fluxCutoff_smooth 2).continuous.comp (continuous_fst.sub continuous_snd)).measurable
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hp := (hb.comp (continuous_fst (Y := Velocity))).measurable.pow_const (n+2)
  have h₁ : Measurable (Function.uncurry (nearDirected n)) := by
    refine hd.mul ?_
    change Measurable (fun x : Velocity × Velocity => directed n x.1 x.2)
    simp only [directed,coulomb_quadratic,cross_norm_sq]
    fun_prop
  have h₂ : Measurable (Function.uncurry (nearScore n f)) :=
    (hd.neg.mul hp).mul (measurable_pairing
      ((hg.diff.continuous.comp continuous_fst).sub (hg.diff.continuous.comp continuous_snd)))
  have h₃ : Measurable (Function.uncurry (bridge n f)) := by
    refine (hd.mul hp).mul ((measurable_pairing
      (hg.diff.continuous.comp continuous_snd)).add (measurable_const.mul ?_))
    change Measurable (fun x : Velocity × Velocity => coulombScalar x.1 (x.1-x.2))
    unfold coulombScalar
    fun_prop
  exact ⟨near_integrable hl hL hf hc h₁ (by positivity : 0 ≤ (n:ℝ)+8) _
      (nearDirected_bound n),
    near_integrable hl hL hf hc h₂ (by positivity : 0 ≤ 3 * G + 5 * H) _ (nearScore_bound n hg),
    near_integrable hl hL hf hc h₃ (by positivity : 0 ≤ 2 * G + 2) _ (bridge_bound n hg)⟩

theorem near_identity (n : ℕ) (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hd : ContDiff ℝ 1 f) (hg : FluxBounds f G H) :
    Integrable (weighted f (nearDirected n)) (volume.prod volume) ∧
    Integrable (weighted f (nearScore n f)) (volume.prod volume) ∧
    (∫ x, weighted f (nearDirected n) x ∂volume.prod volume) =
      ∫ x, weighted f (nearScore n f) x ∂volume.prod volume := by
  obtain ⟨h₁,h₂,h₃⟩ := integrability n hl hL hf hd.continuous hg
  have hzero : (∫ x, weighted f (bridge n f) x ∂volume.prod volume) = 0 := by
    rw [integral_prod _ h₃]
    simp only [weighted,integral_const_mul,second_zero n hd hf.pos,mul_zero,integral_zero]
  have hz : (∫ x, weighted f (nearDirected n) x - weighted f (nearScore n f) x +
      weighted f (bridge n f) x ∂volume.prod volume) = 0 := by
    rw [integral_prod_symm _ ((h₁.sub' h₂).add'' h₃),← integral_zero (μ := (volume : Measure Velocity)) (G := ℝ)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    rw [← mul_zero (f w),← first_zero n hd hf.pos w,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    unfold weighted
    ring
  rw [integral_add (h₁.sub' h₂) h₃,integral_sub h₁ h₂,hzero,add_zero] at hz
  exact ⟨h₁,h₂,sub_eq_zero.mp hz⟩

end FengWangKac.MomentGrowth
