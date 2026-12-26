import FengWangKac.InitialBarrier

/-!
# A signed cubic barrier with a translating center

Only the region where this function is positive enters the maximum
principle. The signed polynomial outside that ball gives global
smoothness without a cutoff at its boundary.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac.LateFloor

def center (y w : Velocity) (s : ℝ) := y + s • w

def bubble (d r k : ℝ) (y w : Velocity) (s : ℝ) (x : Velocity) :=
  d * exp (-k*s) * (r^2 - ‖x - center y w s‖^2)^3

theorem bubble_space (d r k : ℝ) (y w : Velocity) (s : ℝ) :
    ContDiff ℝ (1+1) (bubble d r k y w s) := by
  unfold bubble
  exact contDiff_const.mul ((contDiff_const.sub
    ((contDiff_id.sub contDiff_const).norm_sq ℝ)).pow 3)

theorem bubble_time (d r k : ℝ) (y w : Velocity) (s : ℝ) (x : Velocity) :
    HasDerivAt (fun t => bubble d r k y w t x)
      (d * exp (-k*s) * (-k * (r^2 - ‖x - center y w s‖^2)^3 +
        6 * (r^2 - ‖x - center y w s‖^2)^2 * ⟪x - center y w s,w⟫_ℝ)) s := by
  have h₁ := (((hasDerivAt_id' s).const_mul (-k)).exp).const_mul d
  have h₂ : HasDerivAt (fun t => x - center y w t) (-w) s :=
    (velocity_line_deriv y w s).const_sub x
  convert h₁.mul ((h₂.norm_sq.const_sub (r^2)).pow 3) using 1
  simp only [Pi.pow_def,inner_neg_right, Nat.cast_ofNat, Nat.reduceSub]
  ring

private theorem radial_deriv (r : ℝ) (y x p : Velocity) (s : ℝ) :
    HasDerivAt (fun t : ℝ => r^2 - ‖x + t • p - y‖^2)
      (-(2 * (⟪x-y,p⟫_ℝ + s * ‖p‖^2))) s := by
  have hd := (velocity_line_deriv x p s).sub_const y
  simpa only [show x + s • p - y = (x-y) + s • p by abel,inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq] using hd.norm_sq.const_sub (r^2)

private theorem second (A r : ℝ) (y x p : Velocity) :
    directionalSecond (fun v => A * (r^2 - ‖v-y‖^2)^3) x p =
      A * (24*(r^2 - ‖x-y‖^2)*⟪x-y,p⟫_ℝ^2 -
        6*(r^2 - ‖x-y‖^2)^2 * ‖p‖^2) := by
  let g (s : ℝ) := r^2 - ‖x + s • p - y‖^2
  let q (s : ℝ) := -(2 * (⟪x-y,p⟫_ℝ + s * ‖p‖^2))
  have he : deriv (fun s : ℝ => A * (g s)^3) = fun s => A * (3 * g s^2 * q s) := by
    funext s
    simpa only [Nat.cast_ofNat, Nat.reduceSub] using
      (((radial_deriv r y x p s).pow 3).const_mul A).deriv
  have hq : HasDerivAt q (-(2*(‖p‖^2))) 0 := by
    simpa only [one_mul] using ((((hasDerivAt_id' (0:ℝ)).mul_const (‖p‖^2)).const_add
      ⟪x-y,p⟫_ℝ).const_mul 2).neg
  change deriv (deriv (fun s : ℝ => A * (g s)^3)) 0 = _
  rw [he]
  have hg : HasDerivAt g (q 0) 0 := radial_deriv r y x p _
  have h' := ((((hg.pow 2).const_mul 3).mul hq).const_mul A).deriv
  simp only [Pi.pow_def,Pi.mul_apply] at h'
  rw [h']
  simp only [g,q,zero_smul,add_zero,zero_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem bubble_laplacian (d r k : ℝ) (y w : Velocity) (s : ℝ) (x : Velocity)
    (S : DiffusionFrame) :
    frameLaplacian S (bubble d r k y w s) x =
      d * exp (-k*s) * (24 * (r^2 - ‖x - center y w s‖^2) * frameQuadratic S (x - center y w s) -
        6 * (r^2 - ‖x - center y w s‖^2)^2 * frameTrace S) := by
  unfold bubble
  simp only [frameLaplacian, frameQuadratic, frameTrace, second, ← mul_sum,sum_sub_distrib]

end FengWangKac.LateFloor
