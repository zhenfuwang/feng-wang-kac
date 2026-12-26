import FengWangKac.UpperBarrierComparison

/-!
# Gaussian upper bounds from polynomial decay

A Gaussian with a growing prefactor suffices on finite time cylinders
and uses only the radial upper estimate. With a trace lower bound one
can take a stationary exterior supersolution and use the polynomial
bound to fix its amplitude on the remaining ball.
-/

noncomputable section
open Real

namespace FengWangKac

variable {P C c A α : ℝ}

private theorem initial_upper {a : InitialBounds} {g : Velocity → ℝ}
    (hi : InitialDensity a g) (hA : a.L₀ ≤ A) (hα : α ≤ 1 / a.L₀) (v : Velocity) :
    g v ≤ A * exp (-α * ‖v‖ ^ 2) := by
  refine (hi.gaussian v).trans (mul_le_mul hA (exp_le_exp.mpr ?_)
    (exp_pos _).le (a.gaussian_pos.le.trans hA))
  rw [show -‖v‖ ^ 2 / a.L₀ = -(1 / a.L₀) * ‖v‖ ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hα) (sq_nonneg _)

/-- Finite-time upper estimate, available before deriving conservation
of mass and a positive lower bound for the trace. -/
theorem finite_gaussian_upper_of_polynomial (a : InitialBounds) (hP : 0 < P) (hC : 0 < C) :
    ∃ A > (0 : ℝ), ∃ α > (0 : ℝ), ∃ K > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ P / bracket v ^ 2) →
      (∀ t, 0 < t → ∀ v, frameQuadratic (σ t v) v ≤ C / bracket v) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ A * exp (K * t) * exp (-α * ‖v‖ ^ 2) := by
  let α := 1 / a.L₀
  have hα : 0 < α := div_pos zero_lt_one a.gaussian_pos
  refine ⟨a.L₀,a.gaussian_pos,α,hα,4 * α ^ 2 * C + 8 * π * P + 1,by positivity,?_⟩
  intro u σ hi h hp hq
  refine UpperBarrier.comparison h hP a.gaussian_pos hp (initial_upper hi le_rfl le_rfl) ?_
  intro t ht v _
  have htr : 0 ≤ frameTrace (σ t v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr := (hq t ht v).trans (div_le_self hC.le (bracket_ge_one v))
  linarith only [mul_nonneg (mul_pos zero_lt_two hα).le htr,
    mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4 * α ^ 2),
    mul_le_mul_of_nonneg_left (UpperBarrier.bounded hP (hp t ht.le v))
      (by positivity : 0 ≤ 8 * π)]

private theorem exterior {S : DiffusionFrame} {x : ℝ} {v : Velocity} (hα : 0 < α) (hc : 0 < c)
    (hsmall : 4 * α * C ≤ c) (hx : x ≤ P / bracket v ^ 2)
    (htr : c / bracket v ≤ frameTrace S) (hq : frameQuadratic S v ≤ C / bracket v)
    (hv : 8 * π * P / (α * c) ≤ bracket v) :
    4 * α ^ 2 * frameQuadratic S v - 2 * α * frameTrace S + 8 * π * x ≤ 0 := by
  have hr := bracket_pos v
  have he : 8 * π * x * bracket v ≤ α * c := by
    apply le_of_mul_le_mul_right _ hr
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hr 2)).mp hx)
      (by positivity : 0 ≤ 8 * π), (div_le_iff₀ (mul_pos hα hc)).mp hv]
  apply le_of_mul_le_mul_right _ hr
  linarith only [he, mul_le_mul_of_nonneg_left hsmall hα.le,
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mp hq) (by positivity : 0 ≤ 4 * α ^ 2),
    mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp htr) (by positivity : 0 ≤ 2 * α)]

/-- Uniform in all classical solutions subject to the same polynomial
upper bound and the same radial diffusion and trace estimates. -/
theorem gaussian_upper_of_polynomial (a : InitialBounds) (hP : 0 < P) (hC : 0 < C)
    (hc : 0 < c) :
    ∃ A > (0 : ℝ), ∃ α > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ P / bracket v ^ 2) →
      (∀ t, 0 < t → ∀ v, c / bracket v ≤ frameTrace (σ t v)) →
      (∀ t, 0 < t → ∀ v, frameQuadratic (σ t v) v ≤ C / bracket v) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ A * exp (-α * ‖v‖ ^ 2) := by
  let α := min (1 / a.L₀) (c / (4 * C))
  have h₀ := a.gaussian_pos
  have hα : 0 < α := by unfold α; positivity
  have hsmall : 4 * α * C ≤ c := by
    rw [mul_comm 4, mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < 4 * C)).mp (min_le_right _ _)
  let R := 8 * π * P / (α * c)
  let A := max a.L₀ (P * exp (α * R ^ 2))
  have hA : 0 < A := h₀.trans_le (le_max_left _ _)
  refine ⟨A,hA,α,hα,?_⟩
  intro u σ hi h hp htr hq
  have hi' := initial_upper hi (show a.L₀ ≤ A from le_max_left _ _)
    (show α ≤ 1 / a.L₀ from min_le_left _ _)
  suffices hu : ∀ t, 0 ≤ t → ∀ v, u t v ≤ A * exp (0 * t) * exp (-α * ‖v‖ ^ 2) by
    simpa only [zero_mul, exp_zero, mul_one] using hu
  refine UpperBarrier.comparison h hP hA hp hi' ?_
  intro t ht v hv
  simp only [zero_mul, exp_zero, mul_one] at hv
  refine exterior hα hc hsmall (hp t ht.le v) (htr t ht v) (hq t ht v) ?_
  by_contra! hR
  have hvr : ‖v‖ ≤ R := (norm_le_bracket v).trans hR.le
  have hb : P ≤ A * exp (-α * ‖v‖ ^ 2) := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvr 2) hα.le)) hP.le).trans
        (le_max_right _ _)
  exact (not_lt.mpr ((UpperBarrier.bounded hP (hp t ht.le v)).trans hb)) hv

end FengWangKac
