import FengWangKac.LocalLandauFiniteBarrier
import FengWangKac.BernsteinQuotient

/-!
# Quadratic and quartic barriers centered at the observation point

The diffusion frame is frozen at the evaluation point. The estimate
uses its upper quadratic form bound exclusively.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac.InitialBarrier

variable {C L : ℝ}

private theorem radius_deriv (y x w : Velocity) (b s : ℝ) :
    HasDerivAt (fun r : ℝ => ‖x + r • w - y‖^2 + b)
      (2 * (⟪x-y,w⟫_ℝ + s * ‖w‖^2)) s := by
  have hd : HasDerivAt (fun r : ℝ => x + r • w - y) w s := by
    simpa using (((hasDerivAt_id' s).smul_const w).const_add x).sub_const y
  simpa only [show x + s • w - y = (x-y) + s • w by abel,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq] using hd.norm_sq.add_const b

theorem second_radius (y x w : Velocity) (b : ℝ) :
    directionalSecond (fun v => ‖v-y‖^2 + b) x w = 2 * ‖w‖^2 := by
  unfold directionalSecond
  rw [show deriv (fun r : ℝ => ‖x+r • w-y‖^2 + b) =
    fun s => 2 * (⟪x-y,w⟫_ℝ + s * ‖w‖^2) from
      funext fun s => (radius_deriv y x w b s).deriv]
  exact ((((hasDerivAt_id' (0:ℝ)).mul_const (‖w‖^2)).const_add ⟪x-y,w⟫_ℝ).const_mul 2).deriv.trans
    (by ring)

theorem trace_bound (S : DiffusionFrame) (hS : ∀ p, frameQuadratic S p ≤ C*‖p‖^2) :
    frameTrace S ≤ 3*C := by
  rw [frameTrace_eq_sum_basis]
  calc
    _ ≤ ∑ _ : Fin 3, C := sum_le_sum fun i _ => by
      simpa using hS (EuclideanSpace.single i 1)
    _ = _ := by simp

theorem lap_radius (S : DiffusionFrame) (y x : Velocity) (b : ℝ) :
    frameLaplacian S (fun v => ‖v-y‖^2 + b) x = 2 * frameTrace S := by
  simp only [frameLaplacian,second_radius,frameTrace,mul_sum]

theorem quartic (y : Velocity) (hC : 0 ≤ C) (hL : 14*C+1 ≤ L)
    (S : DiffusionFrame) (hS : ∀ p, frameQuadratic S p ≤ C*‖p‖^2)
    (t : ℝ) (ht : 0 ≤ t) (x : Velocity) :
    ‖x-y‖^2 + L*t ≤ scoreOperator S 0 (fun s v => (‖v-y‖^2+L*s)^2) t x := by
  let r := fun v : Velocity => ‖v-y‖^2 + L*t
  have hr : ContDiff ℝ (1+1) r := ((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const
  have hd := ((hasDerivAt_id' t).const_mul L).const_add (‖x-y‖^2)
  have he (w : Velocity) : ⟪gradient r x,w⟫_ℝ = 2 * ⟪x-y,w⟫_ℝ := by
    rw [← velocity_deriv_zero (hr.differentiable (by simp) x) w]
    simpa [r] using (radius_deriv y x w (L*t) 0).deriv
  have hq : frameBilinear S (gradient r x) (gradient r x) = 4 * frameQuadratic S (x-y) := by
    simp only [frameBilinear,frameQuadratic,he,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h₀ : 0 ≤ L := by linarith
  have hx : 0 ≤ r x := by unfold r; positivity
  have ha : frameQuadratic S (x-y) ≤ C * r x :=
    (hS _).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg h₀ ht)) hC)
  have hd' := (hd.pow 2).deriv
  simp only [Pi.pow_def] at hd'
  rw [scoreOperator,hd']
  simp only [show ∀ p, frameBilinear S 0 p = 0 by simp [frameBilinear],mul_zero,sub_zero,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  change r x ≤ 2 * r x * L - frameLaplacian S (fun v => r v ^ 2) x
  rw [show (fun v => r v ^ 2) = (fun v => r v * r v) from funext fun _ => sq _,
    frameLaplacian_mul hr hr, hq,show frameLaplacian S r x = _ from lap_radius S y x (L*t)]
  linarith only [hx,ha,mul_le_mul_of_nonneg_right (trace_bound S hS) hx,
    mul_le_mul_of_nonneg_right hL hx, mul_nonneg hC hx]

end FengWangKac.InitialBarrier
