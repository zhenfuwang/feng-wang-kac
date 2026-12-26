import FengWangKac.InitialVectorDifferenceBasic

/-! # Fourth-order penalty along a coupled diffusion line -/

noncomputable section
open Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac.InitialVectorDifference
open InitialDifference

variable {A B : ℝ} {x y h : Velocity}

private theorem radius (x p : Velocity) :
    ContDiff ℝ (1+1) (fun r : ℝ => ‖x+r • p‖^2) ∧
    deriv (fun r : ℝ => ‖x+r • p‖^2) 0 = 2 * ⟪x,p⟫_ℝ ∧
    deriv (deriv (fun r : ℝ => ‖x+r • p‖^2)) 0 = 2 * ‖p‖^2 := by
  have hc : ContDiff ℝ (1+1) (fun r : ℝ => x+r • p) := by fun_prop
  refine ⟨hc.norm_sq ℝ,?_,?_⟩
  · simpa using (velocity_line_deriv x p 0).norm_sq.deriv
  · simpa [directionalSecond] using InitialBarrier.second_radius 0 x p 0

theorem quartic_line (A B : ℝ) (y x h p q : Velocity) :
    ContDiff ℝ (1+1) (fun r : ℝ => quartic A B y (x+r • p) (h+r • q)) ∧
    deriv (deriv (fun r : ℝ => quartic A B y (x+r • p) (h+r • q))) 0 =
      ‖h‖^4 * (B * (2 * ‖p‖^2 + 2 * ‖q‖^2)) +
      (A + B * (‖x-y‖^2 + ‖h‖^2)) * (4 * ‖h‖^2 * ‖q‖^2 + 8 * ⟪h,q⟫_ℝ^2) +
      16 * ‖h‖^2 * B * (⟪h,q⟫_ℝ * ⟪x-y,p⟫_ℝ + ⟪h,q⟫_ℝ^2) := by
  obtain ⟨hu,du,ddu⟩ := radius (x-y) p
  obtain ⟨hv,dv,ddv⟩ := radius h q
  have hw := (contDiff_const (c := B)).mul (hu.add hv)
  have hz := (contDiff_const (c := A)).add hw
  have hd := hv.differentiable (by simp) 0
  simp only [quartic,show ∀ r : ℝ, x+r • p-y = x-y+r • p from fun _ => by abel,
    show ∀ a : ℝ, a^4 = a^2 * a^2 from fun a => by ring]
  refine ⟨(hv.mul hv).mul hz,?_⟩
  rw [second_mul (hv.mul hv) hz,second_add (contDiff_const (c := A)) hw,
    second_const_mul (hu.add hv),second_add hu hv,second_mul hv hv,deriv_fun_mul hd hd,
    ddu,ddv,dv,deriv_const_add,deriv_const_mul B ((hu.add hv).differentiable (by simp) 0),
    deriv_fun_add (hu.differentiable (by simp) 0) hd,du,dv]
  simp only [deriv_const',zero_smul,add_zero]
  ring

theorem quartic_le (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : ‖x-y‖ ≤ 1) (hh : ‖h‖ ≤ 1)
    (p q : Velocity) :
    deriv (deriv (fun r : ℝ => quartic A B y (x+r • p) (h+r • q))) 0 ≤
      10 * B * ‖h‖^4 * ‖p‖^2 + (12*A + 50*B) * ‖h‖^2 * ‖q‖^2 := by
  rw [(quartic_line A B y x h p q).2]
  have h₁ := abs_real_inner_le_norm h q
  have h₂ := (abs_real_inner_le_norm (x-y) p).trans
    (mul_le_of_le_one_left (norm_nonneg _) hx)
  have h₃ : ⟪h,q⟫_ℝ * ⟪x-y,p⟫_ℝ ≤ ‖h‖ * ‖p‖ * ‖q‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_right_comm ‖h‖]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
  have h₄ : 2 * (⟪h,q⟫_ℝ * ⟪x-y,p⟫_ℝ) ≤ ‖h‖^2 * ‖p‖^2 + ‖q‖^2 :=
    by nlinarith only [h₃,sq_nonneg (‖h‖ * ‖p‖ - ‖q‖)]
  have h₅ : ⟪h,q⟫_ℝ^2 ≤ ‖h‖^2 * ‖q‖^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₆ := pow_le_one₀ (norm_nonneg _) hx (n := 2)
  have h₇ := pow_le_one₀ (norm_nonneg _) hh (n := 2)
  have h₈ : (A + B * (‖x-y‖^2 + ‖h‖^2)) * (4 * ‖h‖^2 * ‖q‖^2 + 8 * ⟪h,q⟫_ℝ^2) ≤
      (A + 2 * B) * (12 * ‖h‖^2 * ‖q‖^2) := by
    exact mul_le_mul (by linarith only [mul_le_mul_of_nonneg_left h₆ hB,
      mul_le_mul_of_nonneg_left h₇ hB]) (by linarith only [h₅]) (by positivity) (by positivity)
  have h₉ : 0 ≤ B * ‖h‖^2 := by positivity
  linarith only [h₈,mul_le_mul_of_nonneg_left h₄ h₉,mul_le_mul_of_nonneg_left h₅ h₉,
    mul_le_mul_of_nonneg_left h₇ (mul_nonneg h₉ (sq_nonneg ‖q‖))]

end FengWangKac.InitialVectorDifference
