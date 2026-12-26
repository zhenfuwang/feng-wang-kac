import FengWangKac.FisherPairBasic
import FengWangKac.MomentNearIntegrability

/-!
# Gaussian domination of the pair variation

The larger velocity controls both the multiplier and the pair defect.
The inverse square majorant is locally integrable in three dimensions.
It lets us use the Gaussian domination already obtained for moment tests.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.FisherPair

open MomentGrowth

variable {f : Velocity → ℝ} {G H l L : ℝ}

theorem directed_bound (h : FluxBounds f G H) {v w : Velocity} (hne : v ≠ w)
    {M : ℝ} (hv : bracket v ≤ M) (hw : bracket w ≤ M) :
    ‖directedDefect f v w‖ ≤
      (180 * H + (3 * G + 5 * H) * G) * M ^ 3 * dominant (v-w) := by
  have hM := (bracket_ge_one v).trans hv
  have hM' := zero_lt_one.trans_le hM
  have hv' := bracket_pos v
  have hw' := bracket_pos w
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  have hz := dominant_pos (v-w)
  have hd := (velocityDivergence_le (h.differentiableAt_flux hne)).trans
    (mul_le_mul_of_nonneg_left (h.flux_derivative_le hne) (by norm_num))
  rw [div_eq_mul_inv] at hd
  have hi := (abs_real_inner_le_norm (collisionFlux f v w) (logGradient f v)).trans
    (mul_le_mul (h.flux_right v w) (h.gradient v) (norm_nonneg _) (by positivity))
  rw [directedDefect,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ((add_le_add hd hi).trans ?_)
  calc
    _ ≤ 3 * (30 * H * (M ^ 2 + M ^ 2) * dominant (v-w)) +
        (3 * G + 5 * H) * M ^ 2 * (G * M) := by
      gcongr
      exact dominant_inv _
    _ ≤ 3 * (30 * H * (M ^ 2 + M ^ 2) * dominant (v-w)) * M +
        (3 * G + 5 * H) * M ^ 2 * (G * M) * dominant (v-w) :=
      add_le_add (le_mul_of_one_le_right (by positivity) hM)
        (le_mul_of_one_le_right (by positivity) (dominant_one _))
    _ = _ := by ring

theorem majorant_integrable (hl : 0 < l) (hL : 0 < L) (hp : GaussianProfile l L f)
    (hc : Continuous f) (B : ℝ) (hB : 0 ≤ B) :
    Integrable (fun p : Velocity × Velocity => f p.1 *
      (B * (bracket p.1 ^ 5 + bracket p.2 ^ 5) * dominant (p.1-p.2) * f p.2))
      (volume.prod volume) := by
  let g := fun v w => B * bracket v ^ 5 * dominant (v-w)
  have hm : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g dominant bracket
    fun_prop
  have hi := near_integrable hl hL hp hc hm hB 5 (by
    intro v w
    have hv := bracket_pos v
    have hz := dominant_pos (v-w)
    exact le_of_eq (abs_of_nonneg (by unfold g; positivity)))
  refine (hi.add'' hi.swap).congr (ae_of_all _ fun ⟨v,w⟩ => ?_)
  simp only [weighted, g, Function.comp_apply, Prod.swap_prod_mk, dominant, norm_sub_rev w v]
  ring

theorem directed_integrable (hl : 0 < l) (hL : 0 < L) (hp : GaussianProfile l L f)
    (hc : Continuous f) (h : FluxBounds f G H) {g : Velocity × Velocity → ℝ}
    (hm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ v w, ‖g (v,w)‖ ≤ B * (max (bracket v) (bracket w)) ^ 2) :
    Integrable (fun p => g p * directedDefect f p.1 p.2 * f p.1 * f p.2)
      (volume.prod volume) := by
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  let C := 180 * H + (3 * G + 5 * H) * G
  have hC : 0 ≤ C := by unfold C; positivity
  refine (majorant_integrable hl hL hp hc (B*C) (by positivity)).mono'
    (((hm.aestronglyMeasurable.mul (directed_measurable h)).mul
      (hc.measurable.comp measurable_fst).aestronglyMeasurable).mul
      (hc.measurable.comp measurable_snd).aestronglyMeasurable) ?_
  filter_upwards [off_diagonal] with ⟨v,w⟩ hne
  change v ≠ w at hne
  let M := max (bracket v) (bracket w)
  have hv : bracket v ≤ M := le_max_left _ _
  have hw : bracket w ≤ M := le_max_right _ _
  have hM := (bracket_pos v).trans_le hv
  have h₁ := hp.pos v
  have h₂ := hp.pos w
  have hz := dominant_pos (v-w)
  have h₃ : M ^ 5 ≤ bracket v ^ 5 + bracket w ^ 5 := by
    have hv' := bracket_pos v
    have hw' := bracket_pos w
    rcases le_total (bracket v) (bracket w) with ht|ht
    · rw [show M = _ from max_eq_right ht]
      exact le_add_of_nonneg_left (by positivity)
    · rw [show M = _ from max_eq_left ht]
      exact le_add_of_nonneg_right (by positivity)
  dsimp only
  rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg h₁.le, Real.norm_of_nonneg h₂.le]
  calc
    _ ≤ B * M ^ 2 * (C * M ^ 3 * dominant (v-w)) * f v * f w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (hb v w) (directed_bound h hne hv hw) (norm_nonneg _) (by positivity))
        h₁.le) h₂.le
    _ = f v * (B * C * M ^ 5 * dominant (v-w) * f w) := by ring
    _ ≤ _ := by gcongr

def first (f : Velocity → ℝ) (p : Velocity × Velocity) :=
  fisherMultiplier f p.1 * pairDefect f p.1 p.2 * f p.1 * f p.2

theorem first_integrable (hl : 0 < l) (hL : 0 < L) (hp : GaussianProfile l L f)
    (hc : Continuous f) (h : FluxBounds f G H) :
    Integrable (first f) (volume.prod volume) := by
  have hH := h.hessian_nonneg
  have hB : 0 ≤ 6 * H + G ^ 2 := by positivity
  have hi := directed_integrable hl hL hp hc h ((multiplier_measurable h).comp measurable_fst)
    hB (by
      intro v w
      refine (multiplier_bound h v).trans ?_
      have hv := bracket_pos v
      gcongr
      exact le_max_left _ _)
  have hj := directed_integrable hl hL hp hc h ((multiplier_measurable h).comp measurable_snd)
    hB (by
      intro v w
      refine (multiplier_bound h w).trans ?_
      have hw := bracket_pos w
      gcongr
      exact le_max_right _ _)
  refine (hi.add'' hj.swap).congr (ae_of_all _ fun ⟨v,w⟩ => ?_)
  simp only [first, pairDefect, Function.comp_apply, Prod.swap_prod_mk]
  ring

theorem pair_eq (f : Velocity → ℝ) :
    fisherPair f = fun p => first f p + first f p.swap := by
  funext p
  simp only [fisherPair, first, pairDefect, Prod.fst_swap, Prod.snd_swap]
  ring

theorem pair_integrable (hl : 0 < l) (hL : 0 < L) (hp : GaussianProfile l L f)
    (hc : Continuous f) (h : FluxBounds f G H) :
    Integrable (fisherPair f) := by
  have hi := first_integrable hl hL hp hc h
  rw [pair_eq, Measure.volume_eq_prod]
  exact hi.add'' hi.swap

end FengWangKac.FisherPair
