import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation for the conditional likelihood

Normalize the higher power by one plus its integral and use weighted
arithmetic-geometric mean. This gives the desired bound even for
likelihoods that vanish on sets of positive measure.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {r : α → ℝ} {p t : ℝ}

private theorem interpolate_point {x Z : ℝ} (hx : 0 ≤ x) (hp : 1 < p)
    (ht : 0 < t) (ht' : t < 1) (hZ : 0 < Z) :
    x ^ (1 + (p - 1) * t) ≤ Z ^ t * ((1-t) * x + t * (x^p / Z)) := by
  have hh := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht'.le)
    ht.le hx (show 0 ≤ x^p / Z by positivity) (by ring)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ Z ^ t))
  rw [Real.div_rpow (by positivity) hZ.le,← Real.rpow_mul hx,
    ← mul_div_assoc,mul_div_cancel₀ _ (by positivity : Z ^ t ≠ 0),
    ← Real.rpow_add_of_nonneg hx (sub_nonneg.mpr ht'.le) (by positivity)]
  ring_nf

theorem interpolate_likelihood (hr : 0 ≤ᵐ[μ] r) (hi : Integrable r μ)
    (hm : (∫ x, r x ∂μ) = 1) (hp : 1 < p) (ht : 0 < t) (ht' : t < 1)
    (hq : Integrable (fun x => r x ^ p) μ) :
    Integrable (fun x => r x ^ (1 + (p-1)*t)) μ ∧
      (∫ x, r x ^ (1 + (p-1)*t) ∂μ) ≤ (1 + ∫ x, r x ^ p ∂μ) ^ t := by
  let Z := 1 + ∫ x, r x ^ p ∂μ
  have hZ : 0 < Z := add_pos_of_pos_of_nonneg one_pos (integral_nonneg_of_ae
    (hr.mono fun _ hx => Real.rpow_nonneg hx _))
  have hw := ((hi.const_mul (1-t)).add ((hq.div_const Z).const_mul t)).const_mul (Z ^ t)
  have he : ∀ᵐ x ∂μ, r x ^ (1 + (p-1)*t) ≤
      Z ^ t * ((1-t)*r x + t*(r x ^ p / Z)) := hr.mono fun _ hx =>
    interpolate_point hx hp ht ht' hZ
  have hs : Integrable (fun x => r x ^ (1+(p-1)*t)) μ := by
    refine hw.mono' (hi.aemeasurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hr,he] with x hx hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
    exact hy
  refine ⟨hs,(integral_mono_ae hs hw he).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (hi.const_mul _) ((hq.div_const Z).const_mul t),
    integral_const_mul,integral_const_mul,hm,integral_div]
  refine mul_le_of_le_one_right (by positivity) ?_
  have hz : (∫ x, r x ^ p ∂μ) / Z ≤ 1 := (div_le_one hZ).mpr
    (le_add_of_nonneg_left zero_le_one)
  linarith only [mul_le_mul_of_nonneg_left hz ht.le]

end FengWangKac.Sharp
