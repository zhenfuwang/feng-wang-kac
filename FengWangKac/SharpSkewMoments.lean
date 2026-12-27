import FengWangKac.SharpSkewCenter

/-!
# Moment criteria for products of score tests

Two fourth moments suffice for the polynomial pair tests, including
one additional factor with a second moment in the weak score term.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.Skew

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {x y a P g : α → ℝ} {C D : ℝ}

theorem weighted_bound (hi : Integrable P ν)
    (hx : Integrable (fun z => x z ^ 4 * P z) ν)
    (hy : Integrable (fun z => y z ^ 4 * P z) ν)
    (ha : Integrable (fun z => a z ^ 2 * P z) ν)
    (hm : AEStronglyMeasurable (fun z => g z * P z) ν)
    (hb : ∀ z, ‖g z‖ ≤ C * (D + x z ^ 4 + y z ^ 4 + a z ^ 2)) :
    Integrable (fun z => g z * P z) ν := by
  refine (((((hi.norm.const_mul D).add hx.norm).add hy.norm).add ha.norm).const_mul C).mono' hm ?_
  filter_upwards with z
  simp only [Pi.add_apply,norm_mul,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ x z ^ 4 by positivity),
    Real.norm_of_nonneg (show 0 ≤ y z ^ 4 by positivity)]
  exact (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)).trans_eq (by ring)

theorem pair_bound (hi : Integrable P ν)
    (hx : Integrable (fun z => x z ^ 4 * P z) ν)
    (hy : Integrable (fun z => y z ^ 4 * P z) ν)
    (hm : Measurable g)
    (hb : ∀ z, ‖g z‖ ≤ C * (D + x z ^ 4 + y z ^ 4)) :
    Integrable (fun z => g z * P z) ν := by
  refine weighted_bound (a := fun _ => 0) (C := C) (D := D) hi hx hy (by simp)
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  simpa using hb

private theorem mixed (x y c d : ℝ) :
    (x+c)*(y^2+d) ≤ 1+c^2+d^2+x^4+y^4 := by
  nlinarith only [sq_nonneg (x+c-(y^2+d)),sq_nonneg (x^2-1),sq_nonneg (x-c),
    sq_nonneg (y^2-d),sq_nonneg (x^2)]

theorem mixed_one (x y : ℝ) : x*y ≤ 1+x^4+y^4 := by
  nlinarith only [sq_nonneg (x-y),sq_nonneg (x^2-1),sq_nonneg (y^2-1),
    sq_nonneg (x^2),sq_nonneg (y^2)]

theorem mixed_score (x y a : ℝ) :
    (8 + 2*a)*x*y ≤ 9*(1+x^4+y^4+a^2) := by
  nlinarith only [mixed_one x y,sq_nonneg (x*y-a),sq_nonneg (x^2-y^2),
    sq_nonneg (x^2),sq_nonneg (y^2),sq_nonneg a]

variable {μ : Measure Velocity} [SFinite μ] {φ : Velocity → Velocity}
  {f : Velocity → ℝ} {G H : ℝ} {v w : α → Velocity}

theorem centered_integrable (h : FluxBounds f G H)
    (hφ : Continuous φ) (h₂ : Integrable (fun w => bracket w ^ 2) μ)
    (h₁ : Integrable (fun v => ‖φ v‖) μ)
    (hi : Integrable P ν) (hv : Measurable v) (hw : Measurable w)
    (hx : Integrable (fun z => ‖φ (v z)‖ ^ 4 * P z) ν)
    (hy : Integrable (fun z => bracket (w z) ^ 4 * P z) ν) :
    Integrable (fun z => center μ (transport f φ) (v z,w z) * P z) ν := by
  refine pair_bound (x := fun z => ‖φ (v z)‖) (y := fun z => bracket (w z))
    (C := 3*G+5*H) (D := 1+(∫ x, ‖φ x‖ ∂μ)^2+(∫ y, bracket y ^ 2 ∂μ)^2) hi hx hy
    ((measurable_center μ (measurable_transport h hφ)).comp (hv.prodMk hw)) fun z => ?_
  apply (norm_center h h₂ h₁ _ _).trans
  rw [mul_assoc]
  have := h.gradient_nonneg
  have := h.hessian_nonneg
  exact mul_le_mul_of_nonneg_left (mixed _ _ _ _) (by positivity)

end FengWangKac.Sharp.Skew
