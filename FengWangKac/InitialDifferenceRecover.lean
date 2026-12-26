import FengWangKac.InitialDifferenceTest

/-! # Recovering the directional Hessian from the increment estimate -/

noncomputable section
open Real Set Metric Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.InitialDifference
open Bernstein

variable {u : Velocity → ℝ} {A B e ρ : ℝ} {y p : Velocity}

theorem second_eq (hu : ContDiff ℝ ∞ u) (x p : Velocity) :
    directionalSecond u x p = ⟪fderiv ℝ (gradient u) x p,p⟫_ℝ := by
  rw [directionalSecond_D hu]
  have hd := (smooth_gradient hu).differentiable (by simp) x
  simpa only [gradient_inner] using D_inner_const hd p p

theorem recover (hu : ContDiff ℝ ∞ u) (hρ : 0 < ρ) (hp : ‖p‖ = 1)
    (hb : ∀ h : Velocity, ‖h‖ ≤ ρ → e * diff u y h ≤ ‖h‖^2 * (A+B*‖h‖^2)) :
    e * directionalSecond u y p ≤ A := by
  have hm : IsLocalMax (fun r : ℝ => e * diff u (y+r • (0:Velocity)) (0+r • p) -
      penalty A B y (y+r • (0:Velocity)) (0+r • p)) 0 := by
    filter_upwards [ball_mem_nhds (0:ℝ) hρ] with r hr
    have hk : ‖r • p‖ ≤ ρ := by
      rw [norm_smul,hp,mul_one]
      simpa using (mem_ball.mp hr).le
    have hz : diff u y 0 = 0 := by simp [diff,two_mul]
    simpa [penalty,hz] using sub_nonpos.mpr (hb _ hk)
  have h₀ : ContDiff ℝ (1+1) u := hu.of_le
    (WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨h₁,h₂⟩ := diff_line h₀ y 0 0 p
  obtain ⟨h₃,h₄⟩ := penalty_line A B y y 0 0 p
  have h₅ := (contDiff_const (c := e)).mul h₁
  have h₆ := h₅.sub h₃
  have h₇ := second_nonpos_at_max (h₆.differentiable (by simp))
    (h₆.deriv'.differentiable le_rfl 0) hm
  rw [second_sub h₅ h₃,second_const_mul h₁,h₂,h₄] at h₇
  simp [hp,second_eq hu] at h₇
  rw [second_eq hu]
  linarith only [h₇]

end FengWangKac.InitialDifference
