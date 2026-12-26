import FengWangKac.KacReciprocalContraction
import FengWangKac.KacReciprocalBounds
import FengWangKac.ParticleEntropyLimitCutoff
import FengWangKac.Equilibrium

/-!
# Rigidity of the product Maxwellian under reciprocal contraction

The bounded reciprocal entropy is integrable for every probability density.
Compact radial tests therefore give a global contraction by exhaustion.
At the product Maxwellian the tangent slope depends only on total energy.
Conservation of its expectation and strict convexity force equality at
every nonnegative time, with no bound on the evolving density.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ}

theorem reciprocal_tangent_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (reciprocal x - reciprocalSlope y * x) - (reciprocal y - reciprocalSlope y * y) =
      (x - y)^2 / ((1+x)*(1+y)^2) := by
  unfold reciprocal reciprocalSlope
  field_simp
  ring

theorem integrable_reciprocal {f : Configuration N → ℝ}
    (hi : Integrable f) (hp : ∀ᵐ V ∂volume, 0 ≤ f V) :
    Integrable (fun V => reciprocal (f V)) := by
  have hm : Measurable reciprocal := by unfold reciprocal; fun_prop
  refine hi.mono' (hm.comp_aemeasurable hi.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hp] with V hv
  rw [Real.norm_eq_abs]
  exact abs_reciprocal_le hv

theorem ReciprocalContraction.integral_le (h : ReciprocalContraction F)
    (hF : IsWeakKacSolution F) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    (∫ V, reciprocal (F t V)) ≤ ∫ V, reciprocal (F r V) := by
  let ψ := fun _ : ℝ => (1 : ℝ)
  have hc : ContDiff ℝ ∞ ψ := contDiff_const
  have hb (x : ℝ) (_ : 0 ≤ x) : ψ x ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have ht (s : ℝ) (hs : 0 ≤ s) := ParticleEntropyLimit.integral_limit hc hb
    (integrable_reciprocal (hF.integrable hs) (hF.nonneg s hs))
  have he := le_of_tendsto_of_tendsto' (ht t (hr.trans hrt)) (ht r hr)
    (fun n => h _ (ParticleEntropyLimit.smooth hc n) (ParticleEntropyLimit.compact ψ n)
      (ParticleEntropyLimit.range hb n) r t hr hrt)
  simpa only [ψ, one_mul] using he

theorem ReciprocalContraction.rigid (h : ReciprocalContraction F) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity maxwellian) (t : ℝ) (ht : 0 ≤ t) :
    F t =ᵐ[volume] tensorDensity maxwellian := by
  let M := tensorDensity (N := N) maxwellian
  have hp (V) : 0 ≤ M V := (tensorDensity_pos maxwellian_pos V).le
  let ψ := reciprocalSlope ∘ maxwellianRadial N
  have hc : Continuous ψ := by
    apply continuousOn_reciprocalSlope.comp_continuous (maxwellianRadial_smooth N).continuous
    intro r
    have := maxwellianScale_pos
    change 0 ≤ maxwellianRadial N r
    unfold maxwellianRadial
    positivity
  have hs (V : Configuration N) : ψ (energy V) = reciprocalSlope (M V) := by
    simp only [ψ, M, tensorDensity_maxwellian, Function.comp_apply]
  have hi : Integrable (fun V => ψ (energy V) * F 0 V) := by
    refine (hF.integrable le_rfl).bdd_mul
      (hc.comp contDiff_energy.continuous).aestronglyMeasurable ⟨1, fun V => ?_⟩
    rw [hs, Real.norm_eq_abs]
    exact abs_reciprocalSlope_le_one (hp V)
  obtain ⟨hi',he⟩ := hF.preservesEnergyLaw ht ψ hc.measurable hi
  let D := fun s V => reciprocal (F s V) - ψ (energy V) * F s V
  have i₀ := integrable_reciprocal (hF.integrable le_rfl) (hF.nonneg 0 le_rfl)
  have it := integrable_reciprocal (hF.integrable ht) (hF.nonneg t ht)
  have j₀ : Integrable (D 0) := i₀.sub hi
  have jt : Integrable (D t) := it.sub hi'
  have hgap : ∀ᵐ V ∂volume, D t V - D 0 V =
      (F t V - M V)^2 / ((1+F t V)*(1+M V)^2) := by
    filter_upwards [h₀, hF.nonneg t ht] with V hv hv'
    change F 0 V = M V at hv
    unfold D
    rw [hv, hs]
    exact reciprocal_tangent_gap hv' (hp V)
  have hn : ∀ᵐ V ∂volume, 0 ≤ D t V - D 0 V := by
    filter_upwards [hgap, hF.nonneg t ht] with V hV hv
    rw [hV]
    have := hp V
    positivity
  have hle : (∫ V, D t V - D 0 V) ≤ 0 := by
    rw [integral_sub jt j₀]
    unfold D
    rw [integral_sub it hi', integral_sub i₀ hi, he]
    exact sub_nonpos.mpr (sub_le_sub_right (h.integral_le hF le_rfl ht) _)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn (jt.sub j₀)).mp
    (hle.antisymm (integral_nonneg_of_ae hn))
  filter_upwards [hgap, hF.nonneg t ht, hzero] with V hV hv hz
  change D t V - D 0 V = 0 at hz
  rw [hV] at hz
  have := hp V
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((div_eq_zero_iff.mp hz).resolve_right (by positivity)))

end FengWangKac
