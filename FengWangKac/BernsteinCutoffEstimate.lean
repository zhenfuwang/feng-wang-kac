import FengWangKac.BernsteinCutoffRadial

/-!
# Uniform error estimates for a radial Bernstein cutoff

Only the ordinary frame bound is needed for the Hessian term. The stronger
radial estimate enters the gradient term, where the growth of Y would
otherwise prevent a bound independent of the radius.
-/

noncomputable section

open Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac

private theorem radial_laplacian_estimate {b a C M d e Q T : ℝ}
    (hb : 0 < b) (ha : 0 ≤ a) (hC : 0 < C) (hM : 0 < M)
    (hr : a * b ^ 2 ≤ 3) (hd : |d| ≤ M) (he : |e| ≤ M)
    (hq : 0 ≤ Q) (ht : 0 ≤ T) (hQ : Q ≤ C / b * b ^ 2) (hT : T ≤ 3 * C / b) :
    b ^ 3 * |e * (2 * a) ^ 2 * Q + d * (2 * a) * T| ≤ 54 * M * C := by
  calc
    _ ≤ b ^ 3 * (|e * (2 * a) ^ 2 * Q| + |d * (2 * a) * T|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ b ^ 3 * (M * (2 * a) ^ 2 * (C / b * b ^ 2) + M * (2 * a) * (3 * C / b)) := by
      rw [abs_mul, abs_mul, abs_mul (d * (2 * a)), abs_mul d, abs_of_nonneg (sq_nonneg (2 * a)), abs_of_nonneg hq,
        abs_of_nonneg (show 0 ≤ 2 * a by positivity), abs_of_nonneg ht]
      gcongr
    _ = 4 * M * C * (a * b ^ 2) ^ 2 + 6 * M * C * (a * b ^ 2) := by
      field_simp
      ring
    _ ≤ 4 * M * C * 3 ^ 2 + 6 * M * C * 3 := by gcongr
    _ = _ := by ring

private theorem radial_gradient_estimate {b a C B M d Q Y x : ℝ}
    (hb : 0 < b) (hb' : 1 ≤ b ^ 2) (ha : 0 ≤ a)
    (hC : 0 < C) (hB : 0 < B) (hM : 0 < M) (hx : 0 < x)
    (hr : a * b ^ 2 ≤ 3) (hd : |d| ≤ M)
    (hq : 0 ≤ Q) (hQ : Q ≤ C / b ^ 3 * b ^ 2) (hY : Y ≤ B * b ^ 2) :
    b ^ 3 * ((2 + 4 * Y) * (x * ((4 * a * d) ^ 2 * Q)) / x) ≤
      144 * (2 + 4 * B) * M ^ 2 * C := by
  have hy : 2 + 4 * Y ≤ (2 + 4 * B) * b ^ 2 := by linarith
  have hd' : (4 * a * d) ^ 2 ≤ (4 * a * M) ^ 2 := by
    rw [mul_pow (4 * a) d, mul_pow (4 * a) M, ← sq_abs d]
    gcongr
  calc
    _ = b ^ 3 * ((2 + 4 * Y) * ((4 * a * d) ^ 2 * Q)) := by field_simp
    _ ≤ b ^ 3 * (((2 + 4 * B) * b ^ 2) * ((4 * a * M) ^ 2 * (C / b ^ 3 * b ^ 2))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hy (mul_le_mul hd' hQ hq (by positivity)) (by positivity) (by positivity)
    _ = 16 * (2 + 4 * B) * M ^ 2 * C * (a * b ^ 2) ^ 2 := by field_simp; ring
    _ ≤ 16 * (2 + 4 * B) * M ^ 2 * C * 3 ^ 2 := by gcongr
    _ = _ := by ring

private theorem trace_bound_of_frame {σ : DiffusionFrame} {C : ℝ} {v : Velocity}
    (hu : ∀ p, frameQuadratic σ p ≤ C / bracket v * ‖p‖ ^ 2) :
    frameTrace σ ≤ 3 * C / bracket v := by
  rw [frameTrace_eq_sum_basis]
  calc
    _ ≤ ∑ _ : Fin 3, C / bracket v := by
      apply sum_le_sum
      intro i _
      simpa only [EuclideanSpace.norm_single, norm_one, one_pow, mul_one] using
        hu (EuclideanSpace.single i 1)
    _ = _ := by simp [mul_div_assoc]

/-- Weighted error bound in the localized maximum principle. The constants
only involve profile derivatives and the two upper bounds on the matrix. -/
theorem bernstein_radial_estimate {η : ℝ → ℝ} {a C B M : ℝ}
    (hη : ContDiff ℝ (1 + 1) η) (ha : 0 ≤ a) (hC : 0 < C) (hB : 0 < B) (hM : 0 < M)
    (v : Velocity) (σ : DiffusionFrame) (Y : ℝ)
    (hr : a * bracket v ^ 2 ≤ 3)
    (hd : |deriv η (a * ‖v‖ ^ 2)| ≤ M)
    (he : |deriv (fun x => η x ^ 2) (a * ‖v‖ ^ 2)| ≤ M)
    (hf : |deriv (deriv (fun x => η x ^ 2)) (a * ‖v‖ ^ 2)| ≤ M)
    (hx : 0 < radialProfile (fun x => η x ^ 2) a v)
    (hu : ∀ p, frameQuadratic σ p ≤ C / bracket v * ‖p‖ ^ 2)
    (hq : frameQuadratic σ v ≤ C / bracket v ^ 3 * ‖v‖ ^ 2)
    (hy : Y ≤ B * bracket v ^ 2) :
    let χ := radialProfile (fun x => η x ^ 2) a
    bracket v ^ 3 * (|frameLaplacian σ χ v| +
      (2 + 4 * Y) * frameQuadratic σ (gradient χ v) / χ v) ≤
        54 * M * C + 144 * (2 + 4 * B) * M ^ 2 * C := by
  have hb := bracket_pos v
  have hb₁ : 1 ≤ bracket v ^ 2 := by rw [bracket_sq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hb₂ : ‖v‖ ^ 2 ≤ bracket v ^ 2 := by rw [bracket_sq]; exact le_add_of_nonneg_left zero_le_one
  have hQ : 0 ≤ frameQuadratic σ v := sum_nonneg fun _ _ => sq_nonneg _
  have hT : 0 ≤ frameTrace σ := sum_nonneg fun _ _ => sq_nonneg _
  dsimp only
  rw [frameLaplacian_radialProfile (hη.pow 2), frameQuadratic_gradient_radialProfile_sq hη,
    mul_add]
  exact add_le_add
    (radial_laplacian_estimate hb ha hC hM hr he hf hQ hT
      ((hu v).trans (mul_le_mul_of_nonneg_left hb₂ (by positivity))) (trace_bound_of_frame hu))
    (radial_gradient_estimate hb hb₁ ha hC hB hM hx hr hd hQ
      (hq.trans (mul_le_mul_of_nonneg_left hb₂ (by positivity))) hy)

end FengWangKac
