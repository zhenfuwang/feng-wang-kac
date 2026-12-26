import FengWangKac.Initial
import FengWangKac.Kernel
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Collision flux

Definition 4.1 and the first and third estimates of Lemma 4.4 of Feng
and Wang, arXiv:2612.05077v1. The assumptions here are the pointwise
logarithmic derivative estimates of Proposition 1.6 at a fixed time.
-/

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

/-- The antisymmetric two-particle vector field `T(v,w)`. -/
def collisionFlux (f : Velocity → ℝ) (v w : Velocity) : Velocity :=
  coulomb (v - w) (logGradient f v - logGradient f w)

/-- The mean field `J(v)`, integrated in the second particle variable. -/
def meanFlux (f : Velocity → ℝ) (v : Velocity) : Velocity :=
  ∫ w, f w • collisionFlux f v w

@[simp] theorem collisionFlux_self (f : Velocity → ℝ) (v : Velocity) :
    collisionFlux f v v = 0 := by simp [collisionFlux]

theorem collisionFlux_swap (f : Velocity → ℝ) (v w : Velocity) :
    collisionFlux f w v = -collisionFlux f v w := by
  have hc (z p : Velocity) : coulomb (-z) (-p) = -coulomb z p := by
    simp only [coulomb, norm_neg, inner_neg_left, inner_neg_right, neg_neg, smul_neg]
    rw [neg_sub_neg, ← neg_sub, smul_neg]
  unfold collisionFlux
  rw [← neg_sub v w, ← neg_sub (logGradient f v) (logGradient f w)]
  exact hc _ _

theorem collisionFlux_orthogonal (f : Velocity → ℝ) (v w : Velocity) :
    ⟪v - w, collisionFlux f v w⟫_ℝ = 0 := coulomb_orthogonal _ _

theorem collisionFlux_radial (f : Velocity → ℝ) (v w : Velocity) :
    ⟪v, collisionFlux f v w⟫_ℝ = ⟪w, collisionFlux f v w⟫_ℝ := by
  simpa only [inner_sub_left, sub_eq_zero] using collisionFlux_orthogonal f v w

/-- Numerical log-gradient and log-Hessian bounds, shared by all the
pointwise flux estimates. -/
structure FluxBounds (f : Velocity → ℝ) (G H : ℝ) : Prop where
  gradient_nonneg : 0 ≤ G
  hessian_nonneg : 0 ≤ H
  diff : Differentiable ℝ (logGradient f)
  gradient : ∀ v, ‖logGradient f v‖ ≤ G * bracket v
  hessian : ∀ v, ‖logHessian f v‖ ≤ H * bracket v ^ 2

theorem InitialDensity.fluxBounds {a : InitialBounds} {f : Velocity → ℝ}
    (h : InitialDensity a f) : FluxBounds f a.L₁ a.L₂ :=
  ⟨a.gradient_pos.le, a.hessian_pos.le, h.gradient_diff, h.gradient_bound, h.hessian_bound⟩

theorem bracket_ge_one (v : Velocity) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem norm_le_bracket (v : Velocity) : ‖v‖ ≤ bracket v :=
  (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)

/-- The Japanese bracket is 1-Lipschitz. -/
theorem bracket_le_dist_add (v w : Velocity) : bracket v ≤ ‖v - w‖ + bracket w := by
  apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (bracket_pos w).le)
  have h : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by simpa using norm_add_le (v - w) w
  rw [bracket_sq, add_sq, bracket_sq]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
    mul_le_mul_of_nonneg_left (norm_le_bracket w) (norm_nonneg (v - w))]

/-- Orthogonal projection is contractive, also with our zero convention. -/
theorem norm_coulomb_le (z p : Velocity) : ‖coulomb z p‖ ≤ ‖p‖ / ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have hn := norm_ne_zero_iff.mpr hz
  rw [coulomb, norm_smul, norm_inv, norm_norm, div_eq_inv_mul ‖p‖]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm p z, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  nlinarith [sq_nonneg ⟪z, p⟫_ℝ]

namespace FluxBounds

variable {f : Velocity → ℝ} {G H : ℝ}

theorem differentiableAt_flux (h : FluxBounds f G H) {v w : Velocity} (hne : v ≠ w) :
    DifferentiableAt ℝ (fun x => collisionFlux f x w) v := by
  have hz := (differentiableAt_fun_id (𝕜 := ℝ) (x := v)).sub_const w
  have hp := (h.diff v).sub_const (logGradient f w)
  have hn := hz.norm ℝ (sub_ne_zero.mpr hne)
  have hn₀ := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  exact (hn.inv hn₀).smul
    (hp.sub (((hz.inner ℝ hp).mul ((hn.fun_pow 2).inv (pow_ne_zero 2 hn₀))).smul hz))

theorem gradient_difference (h : FluxBounds f G H) (v w : Velocity) :
    ‖logGradient f v - logGradient f w‖ ≤ G * (bracket v + bracket w) := by
  rw [mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (h.gradient v) (h.gradient w))

/-- Mean value estimate on the closed ball through the two endpoints. -/
theorem gradient_difference_mvt (h : FluxBounds f G H) (v w : Velocity) :
    ‖logGradient f v - logGradient f w‖ ≤
      H * (bracket v ^ 2 + bracket w ^ 2) * ‖v - w‖ := by
  let R := max ‖v‖ ‖w‖
  have hbound (x : Velocity) (hx : x ∈ Metric.closedBall (0 : Velocity) R) :
      ‖fderiv ℝ (logGradient f) x‖ ≤ H * (bracket v ^ 2 + bracket w ^ 2) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    apply (h.hessian x).trans
    apply mul_le_mul_of_nonneg_left _ h.hessian_nonneg
    simp only [bracket_sq]
    rcases le_max_iff.mp hx with hle | hle <;>
      linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2, sq_nonneg ‖v‖, sq_nonneg ‖w‖]
  exact (convex_closedBall (0 : Velocity) R).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.diff x) hbound (x := w) (y := v)
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_right _ _)
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_left _ _)

theorem flux_right (h : FluxBounds f G H) (v w : Velocity) :
    ‖collisionFlux f v w‖ ≤ (3 * G + 5 * H) * bracket w ^ 2 := by
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  by_cases he : v = w
  · subst v
    rw [collisionFlux_self, norm_zero]
    positivity
  have hn := norm_sub_pos_iff.mpr he
  refine (norm_coulomb_le _ _).trans ((div_le_iff₀ hn).mpr ?_)
  by_cases hnear : bracket v ≤ 2 * bracket w
  · apply (h.gradient_difference_mvt v w).trans
    apply mul_le_mul_of_nonneg_right _ hn.le
    have hx := pow_le_pow_left₀ (bracket_pos v).le hnear 2
    linarith only [mul_le_mul_of_nonneg_left hx hH, mul_nonneg hG (sq_nonneg (bracket w))]
  · have hfar : bracket v + bracket w ≤ 3 * ‖v - w‖ := by
      linarith only [bracket_le_dist_add v w, hnear]
    calc
      _ ≤ G * (bracket v + bracket w) := h.gradient_difference v w
      _ ≤ G * (3 * ‖v - w‖) := mul_le_mul_of_nonneg_left hfar hG
      _ = 3 * G * ‖v - w‖ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hn.le
        exact (le_add_of_nonneg_right (by positivity : 0 ≤ 5 * H)).trans
          (le_mul_of_one_le_right (by positivity) (by rw [bracket_sq]; simp))

/-- First inequality of Lemma 4.4. -/
theorem flux_le (h : FluxBounds f G H) (v w : Velocity) :
    ‖collisionFlux f v w‖ ≤ (3 * G + 5 * H) * min (bracket v ^ 2) (bracket w ^ 2) := by
  rcases min_choice (bracket v ^ 2) (bracket w ^ 2) with hv | hw
  · rw [hv, collisionFlux_swap f w v, norm_neg]
    exact h.flux_right w v
  · rw [hw]
    exact h.flux_right v w

private theorem min_sq_mul_add_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (a ^ 2) (b ^ 2) * (a + b) ^ 2 ≤ 4 * a ^ 2 * b ^ 2 := by
  rcases le_total a b with h | h
  · have hle : a + b ≤ 2 * b := by linarith
    rw [min_eq_left (pow_le_pow_left₀ ha h 2)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg ha hb) hle 2)
      (sq_nonneg a)).trans_eq (by ring)
  · have hle : a + b ≤ 2 * a := by linarith
    rw [min_eq_right (pow_le_pow_left₀ hb h 2)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg ha hb) hle 2)
      (sq_nonneg b)).trans_eq (by ring)

/-- The collision energy estimate of Lemma 4.4 follows directly from the
minimum in the first inequality and the log-gradient growth bound. -/
theorem pair_energy_le (h : FluxBounds f G H) (v w : Velocity) :
    |⟪collisionFlux f v w, logGradient f v - logGradient f w⟫_ℝ| ≤
      4 * G * (3 * G + 5 * H) * (bracket v ^ 2 * bracket w ^ 2) /
        (bracket v + bracket w) := by
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  have hsum := add_pos (bracket_pos v) (bracket_pos w)
  have h₁ := (abs_real_inner_le_norm _ _).trans (mul_le_mul (h.flux_le v w)
    (h.gradient_difference v w) (norm_nonneg _) (by positivity))
  refine h₁.trans ((le_div_iff₀ hsum).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left
    (min_sq_mul_add_sq (bracket_pos v).le (bracket_pos w).le)
    (by positivity : 0 ≤ G * (3 * G + 5 * H))]

end FluxBounds

end FengWangKac
