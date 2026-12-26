import FengWangKac.LandauDerivativeBernsteinBounds

/-!
# Bernstein differential inequality, Lemma 2.4

Estimate the right-hand side of the Bernstein identity by the quadratic
form in the score. The cubic term costs a factor of the square root of
the auxiliary function. The Gaussian decay absorbs the reaction terms.
-/

noncomputable section
open Real
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {C c U B R M : ℝ}

/-- Right-hand side of Lemma 2.3 with the logarithmic Hessian frozen. -/
def bernsteinRemainder (U : ℝ) (f : Velocity → ℝ) (σ : Velocity → DiffusionFrame)
    (v : Velocity) (H : Velocity →L[ℝ] Velocity) : ℝ :=
  let p := logGradient f v
  (-2 * (∑ i, ‖H (σ v i)‖ ^ 2) + 2 * fderiv ℝ (fun x => frameHessian (σ x) H) v p +
    2 * fderiv ℝ (fun x => landauQuadratic f x p) v p + 16 * π * f v * ‖p‖ ^ 2 -
    (landauQuadratic f v p - 8 * π * f v) * bernsteinPsi U f v) / bernsteinY U f v

theorem bernstein_score_le {Y : ℝ} (hB : 0 < B) (hY : 0 < Y) (p v : Velocity)
    (hY' : Y ≤ B * bracket v ^ 2) :
    ‖p‖ / bracket v ≤ √B * √(‖p‖ ^ 2 / Y) := by
  have hv := bracket_pos v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt hB.le, sq_sqrt (by positivity), div_pow, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) hY]
  linarith only [mul_le_mul_of_nonneg_left hY' (sq_nonneg ‖p‖)]

private theorem reaction_le (h : LandauAnisotropicBounds f C c)
    (v p : Velocity) (hf : 0 ≤ f v) (hR : 0 < R) (hw : f v * bracket v ^ 3 ≤ R)
    {z : ℝ} (hz : z ≤ ‖p‖ ^ 2) :
    16 * π * f v * ‖p‖ ^ 2 + 8 * π * f v * z ≤
      24 * π * R / c * landauQuadratic f v p := by
  have hc := h.lower_pos
  have hv := bracket_pos v
  have hi : f v * ‖p‖ ^ 2 ≤ R / c * landauQuadratic f v p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.isotropic_lower v p) (by positivity))
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg ‖p‖)]
  rw [mul_div_assoc (24 * π) R c]
  linarith only [mul_le_mul_of_nonneg_left hi pi_pos.le,
    mul_le_mul_of_nonneg_left hz (mul_nonneg pi_pos.le hf)]

private theorem cubic_le (h : LandauAnisotropicBounds f C c)
    (v p : Velocity) (hB : 0 < B) {Y : ℝ} (hY : 0 < Y) (hY' : Y ≤ B * bracket v ^ 2) :
    2 * fderiv ℝ (fun x => landauQuadratic f x p) v p ≤
      (2 * C / c * √B) * √(‖p‖ ^ 2 / Y) * landauQuadratic f v p := by
  have hc := h.lower_pos
  have hC := h.upper_pos
  have hs := bernstein_score_le hB hY p v hY'
  have hq := h.quadratic_nonneg v p
  have he := (le_abs_self _).trans (h.cubic_control v p)
  refine (mul_le_mul_of_nonneg_left he zero_le_two).trans ?_
  convert mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * C / c * landauQuadratic f v p)
    using 1 <;> ring

theorem LandauAnisotropicBounds.bernstein_remainder (h : LandauAnisotropicBounds f C c)
    (v : Velocity) (hf : 0 ≤ f v) (hB : 0 < B) (hY : 1 ≤ bernsteinY U f v)
    (hY' : bernsteinY U f v ≤ B * bracket v ^ 2)
    (hR : 0 < R) (hw : f v * bracket v ^ 3 ≤ R)
    (hM₁ : 12 * C ^ 2 / c ^ 2 + 24 * π * R / c ≤ M) (hM₂ : 2 * C / c * √B ≤ M)
    (H : Velocity →L[ℝ] Velocity) (hH : ∀ x y, ⟪H x, y⟫_ℝ = ⟪H y, x⟫_ℝ)
    (σ : Velocity → DiffusionFrame) (hσ : ∀ x q, frameQuadratic (σ x) q = landauQuadratic f x q) :
    bernsteinRemainder U f σ v H ≤
      landauQuadratic f v (logGradient f v) / bernsteinY U f v *
        (M + M * √(bernsteinPsi U f v) - bernsteinPsi U f v) := by
  let p := logGradient f v
  have hy := zero_lt_one.trans_le hY
  have hz : bernsteinPsi U f v ≤ ‖p‖ ^ 2 := div_le_self (sq_nonneg _) hY
  have hd := h.quadratic_nonneg v p
  have h₁ := h.hessian_absorb H hH σ hσ v p
  have h₂ := cubic_le h v p hB hy hY'
  change 2 * fderiv ℝ (fun x => landauQuadratic f x p) v p ≤
    _ * √(bernsteinPsi U f v) * landauQuadratic f v p at h₂
  have h₃ := reaction_le h v p hf hR hw hz
  unfold bernsteinRemainder
  dsimp only
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hy.le
  rw [show logGradient f v = p from rfl]
  linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_right hM₁ hd,
    mul_le_mul_of_nonneg_right hM₂ (mul_nonneg (sqrt_nonneg (bernsteinPsi U f v)) hd)]

end FengWangKac
