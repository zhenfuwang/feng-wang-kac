import FengWangKac.InitialDifferencePenalty

/-! # Bounding the penalty in terms of the two frame traces -/

noncomputable section
open Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac.InitialDifference

variable {A B : ℝ} {y x h : Velocity}

theorem penalty_le (hB : 0 ≤ B) (hx : ‖x-y‖ ≤ 1) (hh : ‖h‖ ≤ 1) (p q : Velocity) :
    deriv (deriv (fun r : ℝ => penalty A B y (x+r • p) (h+r • q))) 0 ≤
      6 * B * ‖h‖^2 * ‖p‖^2 + (2*A + 18*B) * ‖q‖^2 := by
  rw [(penalty_line A B y x h p q).2]
  have h₁ := abs_real_inner_le_norm h q
  have h₂ := (abs_real_inner_le_norm (x-y) p).trans
    (mul_le_of_le_one_left (norm_nonneg _) hx)
  have h₃ : ⟪h,q⟫_ℝ * ⟪x-y,p⟫_ℝ ≤ ‖h‖ * ‖p‖ * ‖q‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_right_comm ‖h‖]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
  have h₄ : 2 * (⟪h,q⟫_ℝ * ⟪x-y,p⟫_ℝ) ≤ ‖h‖^2 * ‖p‖^2 + ‖q‖^2 :=
    by nlinarith only [h₃,sq_nonneg (‖h‖ * ‖p‖ - ‖q‖)]
  have h₅ : ⟪h,q⟫_ℝ ^ 2 ≤ ‖q‖ ^ 2 := sq_le_sq.mpr (by
    rw [abs_norm]
    exact h₁.trans (mul_le_of_le_one_left (norm_nonneg _) hh))
  have h₆ := pow_le_one₀ (norm_nonneg _) hx (n := 2)
  have h₇ := pow_le_one₀ (norm_nonneg _) hh (n := 2)
  have ht : 0 ≤ B * ‖q‖^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left h₄ hB,mul_le_mul_of_nonneg_left h₅ hB,
    mul_le_mul_of_nonneg_right h₆ ht,mul_le_mul_of_nonneg_right h₇ ht]

theorem lap_bound {e : ℝ} {u : Velocity → ℝ} (hu : ContDiff ℝ (1+1) u)
    (hB : 0 ≤ B) (hx : ‖x-y‖ ≤ 1) (hh : ‖h‖ ≤ 1)
    (hm : ∀ p q : Velocity, IsLocalMax
      (fun r : ℝ => e * diff u (x+r • p) (h+r • q) -
        penalty A B y (x+r • p) (h+r • q)) 0) (S b : DiffusionFrame) :
    e * (frameLaplacian (fun i => S i + b i) u (x+h) +
      frameLaplacian (fun i => S i - b i) u (x-h) - 2 * frameLaplacian S u x) ≤
      6 * B * ‖h‖^2 * frameTrace S + (2*A + 18*B) * frameTrace b := by
  simp only [frameLaplacian,frameTrace,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨h₁,h₂⟩ := diff_line hu x h (S i) (b i)
  have h₃ := (penalty_line A B y x h (S i) (b i)).1
  have h₄ := (contDiff_const (c := e)).mul h₁
  have h₅ := h₄.sub h₃
  have h₆ := second_nonpos_at_max (h₅.differentiable (by simp))
    (h₅.deriv'.differentiable le_rfl 0) (hm (S i) (b i))
  rw [second_sub h₄ h₃,second_const_mul h₁,h₂] at h₆
  exact (sub_nonpos.mp h₆).trans (penalty_le hB hx hh (S i) (b i))

end FengWangKac.InitialDifference
