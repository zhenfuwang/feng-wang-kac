import FengWangKac.InitialDifferenceLine

/-! # Second derivative of the spatial penalty for a velocity increment -/

noncomputable section
open Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac.InitialDifference

private theorem sq_line (x p : Velocity) :
    ContDiff ℝ (1+1) (fun r : ℝ => ‖x+r • p‖^2) ∧
    deriv (fun r : ℝ => ‖x+r • p‖^2) 0 = 2 * ⟪x,p⟫_ℝ ∧
    deriv (deriv (fun r : ℝ => ‖x+r • p‖^2)) 0 = 2 * ‖p‖^2 := by
  have hc : ContDiff ℝ (1+1) (fun r : ℝ => x+r • p) := by fun_prop
  refine ⟨hc.norm_sq ℝ,?_,?_⟩
  · simpa using (velocity_line_deriv x p 0).norm_sq.deriv
  · simpa [directionalSecond] using InitialBarrier.second_radius 0 x p 0

theorem penalty_line (A B : ℝ) (y x h p q : Velocity) :
    ContDiff ℝ (1+1) (fun r : ℝ => penalty A B y (x+r • p) (h+r • q)) ∧
    deriv (deriv (fun r : ℝ => penalty A B y (x+r • p) (h+r • q))) 0 =
      ‖h‖^2 * (B * (2 * ‖p‖^2 + 2 * ‖q‖^2)) +
      (A + B * (‖x-y‖^2 + ‖h‖^2)) * (2 * ‖q‖^2) +
      2 * (2 * ⟪h,q⟫_ℝ * (B * (2 * ⟪x-y,p⟫_ℝ + 2 * ⟪h,q⟫_ℝ))) := by
  obtain ⟨hu,du,ddu⟩ := sq_line (x-y) p
  obtain ⟨hv,dv,ddv⟩ := sq_line h q
  have hw := (contDiff_const (c := B)).mul (hu.add hv)
  have hz := (contDiff_const (c := A)).add hw
  simp only [penalty,show ∀ r : ℝ, x+r • p-y = x-y+r • p from fun _ => by abel]
  refine ⟨hv.mul hz,?_⟩
  rw [second_mul hv hz,second_add (contDiff_const (c := A)) hw,
    second_const_mul (hu.add hv),second_add hu hv,ddu,ddv,dv,
    deriv_const_add,deriv_const_mul B ((hu.add hv).differentiable (by simp) 0),
    deriv_fun_add (hu.differentiable (by simp) 0) (hv.differentiable (by simp) 0),du,dv]
  simp

end FengWangKac.InitialDifference
