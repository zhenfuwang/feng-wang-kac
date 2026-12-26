import FengWangKac.LogFloorQuotient

/-!
# Dissipation for the squared logarithmic denominator

The numerator contains a negative term with factor 2(Y - 1).
For Y at least two this absorbs the coefficient error at large
values of the quotient without an upper bound on Y.
-/

noncomputable section
open Real Set
open scoped InnerProductSpace ContDiff

namespace FengWangKac
open Bernstein

private theorem double_log_algebra {X Y z Q A B C D F M : ℝ}
    (hy : 2 ≤ Y) (hz : 0 ≤ z) (hQ : 0 ≤ Q)
    (hA : A ≤ D * Q) (hB : B ≤ M * √z * Y * Q)
    (hF : 0 ≤ F) (hX : Y * z ≤ X)
    (hD : D * Q + 4 * F * X ≤ M * Q) (hM : 0 ≤ M)
    (hC : C = A + B + 2 * F * X) :
    (C - z * (2 * Y * (Q - F) - 2 * Q)) / Y ^ 2 ≤ Q / Y * (M + M * √z - z) := by
  have hY : 0 < Y := by linarith only [hy]
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, sq,
    ← mul_assoc, mul_div_cancel_right₀ _ hY.ne']
  linarith only [hA,hB,hC,hD,mul_le_mul_of_nonneg_left hX hF,
    mul_le_mul_of_nonneg_right (show 1 ≤ Y by linarith only [hy]) (mul_nonneg hM hQ),
    mul_le_mul_of_nonneg_right hy (mul_nonneg hQ hz)]

theorem LandauAnisotropicBounds.double_log_remainder {f : Velocity → ℝ}
    {C c U R M : ℝ} (h : LandauAnisotropicBounds f C c)
    (v : Velocity) (hf : 0 ≤ f v) (hY : 2 ≤ bernsteinY U f v)
    (hR : 0 < R) (hw : f v * bracket v ^ 3 ≤ R)
    (hM₁ : 12 * C ^ 2 / c ^ 2 + 32 * π * R / c ≤ M) (hM₂ : 2 * C / c ≤ M)
    (H : Velocity →L[ℝ] Velocity) (hH : ∀ x y, ⟪H x, y⟫_ℝ = ⟪H y, x⟫_ℝ)
    (σ : Velocity → DiffusionFrame) (hσ : ∀ x q, frameQuadratic (σ x) q = landauQuadratic f x q) :
    let p := logGradient f v
    let Y := bernsteinY U f v
    let Q := landauQuadratic f v p
    let z := doubleLogScore U f v
    (-2 * (∑ i, ‖H (σ v i)‖ ^ 2) + 2 * fderiv ℝ (fun x => frameHessian (σ x) H) v p +
      2 * fderiv ℝ (fun x => landauQuadratic f x p) v p + 16 * π * f v * ‖p‖ ^ 2 -
      z * (2 * Y * (Q - 8 * π * f v) - 2 * Q)) / Y ^ 2 ≤ Q / Y * (M + M * √z - z) := by
  let p := logGradient f v
  let Y := bernsteinY U f v
  let z := doubleLogScore U f v
  have hc := h.lower_pos
  have hC := h.upper_pos
  have hv := bracket_pos v
  have hq := h.quadratic_nonneg v p
  have hy : 0 < Y := zero_lt_two.trans_le hY
  have hz : 0 ≤ z := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm := (by positivity : 0 ≤ 2 * C / c).trans hM₂
  have he : ‖p‖ = √z * Y := by
    change ‖p‖ = √(‖p‖ ^ 2 / Y ^ 2) * Y
    rw [sqrt_div (sq_nonneg _),sqrt_sq hy.le,sqrt_sq (norm_nonneg _),div_mul_cancel₀ _ hy.ne']
  have hh := h.hessian_absorb H hH σ hσ v p
  refine double_log_algebra (X := ‖p‖ ^ 2)
    (B := 2 * fderiv ℝ (fun x => landauQuadratic f x p) v p) hY hz hq hh ?_
    (by positivity) ?_ ?_ hm (by ring)
  · have hb := (le_abs_self _).trans (h.cubic_control v p)
    refine (mul_le_mul_of_nonneg_left hb zero_le_two).trans ?_
    rw [show 2 * (C / c * (‖p‖ / bracket v) * landauQuadratic f v p) =
      2 * C / c * (‖p‖ / bracket v) * landauQuadratic f v p by ring, mul_assoc M]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hM₂
      ((div_le_self (norm_nonneg _) (bracket_ge_one v)).trans_eq he) (by positivity) hm) hq
  · change Y * z ≤ ‖p‖ ^ 2
    rw [he,mul_pow,sq_sqrt hz]
    nlinarith only [mul_le_mul_of_nonneg_left (show Y ≤ Y ^ 2 from
      le_self_pow₀ (one_le_two.trans hY) (by decide)) hz]
  · have hi : f v * ‖p‖ ^ 2 ≤ R / c * landauQuadratic f v p := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.isotropic_lower v p) (by positivity))
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg ‖p‖)]
    rw [mul_div_assoc (32 * π) R c] at hM₁
    linarith only [mul_le_mul_of_nonneg_left hi pi_pos.le, mul_le_mul_of_nonneg_right hM₁ hq]

end FengWangKac
