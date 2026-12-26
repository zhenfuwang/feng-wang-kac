import FengWangKac.LocalLandauFiniteCeiling
import FengWangKac.LocalLandauFiniteMoments

/-!
# Local boundedness from the inverse-square integral

The diffusion upper bound supplies a positive Gaussian lower profile.
Normalize that common minorant to get coercivity, with a constant
that may depend on the observation interval. The sixteenth moment
and the weighted maximum argument give boundedness on each interval.
-/

noncomputable section
open MeasureTheory Set Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac.FiniteCeiling

variable {a : InitialBounds} {g : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {I T : ℝ}

private theorem minorant (h : IsClassicalLandauSolution g σ) (hi : InitialDensity a (g 0))
    (hI : 0 < I) (hw : ∀ s, 0 < s → s ≤ T → Data (g s) I) :
    ∃ f : Velocity → ℝ, Continuous f ∧ (∀ v, 0 < f v) ∧
      ∀ s, 0 ≤ s → s ≤ T → ∀ v, f v ≤ g s v := by
  let C := 1 + I
  have hC : 0 < C := by unfold C; positivity
  let d := exp (-log maxwellianScale - 3 / 2 - 8 * a.L₁)
  let b := 2 * a.L₁
  let κ := 2 * b * (3 * C) + 1
  have hd : 0 < d := exp_pos _
  have hκ : 0 ≤ κ := by
    have := a.gradient_pos
    unfold κ b
    positivity
  refine ⟨gaussianBarrier d b κ T,by unfold gaussianBarrier; fun_prop,
    gaussianBarrier_pos hd _ _ _,fun s hs hsT v => ?_⟩
  have hb : gaussianBarrier d b κ s v ≤ g s v :=
    h.finite_lower_until hi hC (fun t ht htT => (hw t ht htT).upper) s hs hsT v
  refine le_trans ?_ hb
  unfold gaussianBarrier
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hsT hκ) _)) hd.le

theorem coefficients (h : IsClassicalLandauSolution g σ) (hi : InitialDensity a (g 0))
    (hT : 0 < T) (hI : 0 < I) (hw : ∀ s, 0 < s → s ≤ T → Data (g s) I) :
    ∃ c > (0:ℝ), ∀ t, 0 < t → t ≤ T →
      Moment.Coefficients (g t) (FisherCoefficient.upper I) c := by
  obtain ⟨f,hf,hp,hb⟩ := minorant h hi hI hw
  have hint : Integrable f := by
    refine (Integrable.of_integral_ne_zero
      ((hw T hT le_rfl).mass.trans_ne one_ne_zero)).mono' hf.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (hp v).le]
    exact hb T hT.le le_rfl v
  let m := ∫ v, f v
  have hm : 0 < m :=
    integral_pos_of_integrable_nonneg_nonzero hf hint (fun v => (hp v).le) (hp 0).ne'
  let q := fun v => f v / m
  have hq : Continuous q := hf.div_const _
  have hq₀ (v) : 0 ≤ q v := div_nonneg (hp v).le hm.le
  have hq₁ : (∫ v, q v) = 1 := by
    unfold q
    rw [integral_div]
    exact div_self hm.ne'
  obtain ⟨c,hc,hl⟩ := landau_anisotropic_lower (hint.div_const m) hq₀
  refine ⟨m*c,mul_pos hm hc,fun t ht htT => ?_⟩
  have h₁ := hw t ht htT
  have hx (p) := FisherCoefficient.estimates h₁.nonneg h₁.mass h₁.hardy p
    (fun v => h₁.landau_hasFDerivAt v p)
  refine ⟨fun p => (hx p).1,?_,fun v p => ((hx p).2 v).1,fun v p => ((hx p).2 v).2⟩
  intro v p
  have hqv := (local_kernel hq hq₀ hq₁ v p).1
  have hb' : m * landauQuadratic q v p ≤ landauQuadratic (g t) v p := by
    unfold landauQuadratic
    rw [← integral_const_mul]
    apply integral_mono (hqv.const_mul m) (h₁.landau_integrable v p)
    intro w
    dsimp only [q]
    rw [mul_left_comm,mul_div_cancel₀ _ hm.ne']
    exact mul_le_mul_of_nonneg_left (hb t ht.le htT w) (coulomb_nonneg _ _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hl q hq₀ hq₁ (ae_of_all _ (fun _ => le_rfl))
    v p hqv) hm.le).trans hb')
  have hv := bracket_pos v
  field_simp
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem bounded (h : IsClassicalLandauSolution g σ) (hi : InitialDensity a (g 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry g) (Ioi 0 ×ˢ univ))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (g z.1) z.2) (Ici 0 ×ˢ univ))
    (hw : ∀ T, 0 < T → ∃ I > (0:ℝ), ∀ s, 0 < s → s ≤ T → Data (g s) I) :
    ∀ T, 0 < T → ∃ K, ∀ t, 0 ≤ t → t ≤ T → ∀ v, g t v ≤ K := by
  have hp (t) (ht : 0 ≤ t) (v) : 0 < g t v := by
    rcases ht.eq_or_lt with rfl|ht
    · exact hi.pos v
    obtain ⟨I,hI,hb⟩ := hw t ht
    obtain ⟨_,_,hp,hb'⟩ := minorant h hi hI hb
    exact (hp v).trans_le (hb' t ht.le le_rfl v)
  intro T hT
  obtain ⟨I,hI,hb⟩ := hw T hT
  obtain ⟨c,hc,ha⟩ := coefficients h hi hT hI hb
  obtain ⟨M,hM,hm⟩ := moments h hi hs hT hI hb 16
  exact ceiling hi h hs hh hp (FisherCoefficient.upper_pos _) hc ha hI
    (fun t ht htT => (hb t ht htT).hardy) (by decide : 15 ≤ 16) hM hm

end FengWangKac.FiniteCeiling
