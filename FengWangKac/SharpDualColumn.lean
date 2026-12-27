import FengWangKac.SharpDualSkewMoment

/-! # Integrating the remaining column of a skew test -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {e : Split N n m} {q : Configuration n → AffineMode}

variable {μ : Measure Velocity} [IsProbabilityMeasure μ]

theorem integrable_via_square {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {E : Type*} [NormedAddCommGroup E] {u : α → E} {b : α → ℝ}
    (hm : AEStronglyMeasurable u ν) (hi : Integrable b ν) (h : ∀ x, ‖u x‖^2 ≤ b x) :
    Integrable u ν := by
  refine ((integrable_const (1:ℝ)).add'' hi).mono' hm (ae_of_all _ fun x => ?_)
  nlinarith only [h x,sq_nonneg (‖u x‖ - 1)]

theorem remainder_joint (h : FluxBounds f G H) (hc : Continuous φ)
    (hi : Integrable (cost φ) μ) (hb : Integrable (fun w => bracket w ^ 8) μ) :
    Integrable (Skew.remainder f φ) (μ.prod μ) :=
  integrable_via_square (remainder_measurable h hc).aestronglyMeasurable
    ((hi.const_mul (skewFactor G H)).mul_prod hb) fun z => remainder_bound h φ z.1 z.2

theorem remainder_column (h : FluxBounds f G H) (hc : Continuous φ)
    (hi : Integrable (cost φ) μ) (hb : Integrable (fun w => bracket w ^ 8) μ) (w : Velocity) :
    Integrable (fun v => Skew.row μ (Skew.remainder f φ) (v,w)) μ := by
  have ht := (remainder_joint h hc hi hb).integral_prod_left
  have hx := (remainder_measurable h hc).comp (measurable_id.prodMk (measurable_const (a := w)))
  have hy := integrable_via_square hx.aestronglyMeasurable
    ((hi.const_mul (skewFactor G H)).mul_const (bracket w^8)) (fun v => remainder_bound h φ v w)
  exact hy.sub ht

variable {t : Velocity × Velocity → ℝ}

omit [IsProbabilityMeasure μ] in
theorem fluctuation_column (hi : ∀ w, Integrable (fun v => Skew.row μ t (v,w)) μ)
    (Y : Configuration n) :
    Integrable (fun v => fluctuation μ t v Y) μ := by
  exact (integrable_finset_sum univ fun j _ => hi (Y j)).const_mul (n:ℝ)⁻¹

omit [IsProbabilityMeasure μ] in
theorem fluctuation_center (hi : ∀ w, Integrable (fun v => Skew.row μ t (v,w)) μ)
    (Y : Configuration n) (v : Velocity) :
    fluctuation μ t v Y - (∫ x, fluctuation μ t x Y ∂μ) =
      (∑ j, Skew.center μ t (v,Y j)) / n := by
  change (n:ℝ)⁻¹ * (∑ j, Skew.row μ t (v,Y j)) -
    (∫ x, (n:ℝ)⁻¹ * (∑ j, Skew.row μ t (x,Y j)) ∂μ) = _
  rw [integral_const_mul,integral_finset_sum _ fun j _ => hi (Y j),← mul_sub,div_eq_inv_mul]
  simp only [Skew.center,sum_sub_distrib]

end FengWangKac.Sharp.DualFlux
