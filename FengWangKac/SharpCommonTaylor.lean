import FengWangKac.OrderedLogProduct

/-! # Uniform Taylor estimates in terms of coordinate derivatives -/

noncomputable section
open Finset Metric Real
open scoped ContDiff
namespace FengWangKac.Sharp.Common
open Higher HigherBernstein Bernstein

def linear (b : Fin 3 → ℝ) : Velocity →L[ℝ] ℝ :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (b i)

theorem linear_apply (b : Fin 3 → ℝ) (w : Velocity) : linear b w = ∑ i, w i * b i := by
  rw [linear,ContinuousLinearMap.sum_apply]
  rfl

theorem linear_basis (b : Fin 3 → ℝ) (i : Fin 3) : linear b (basis i) = b i := by
  simp [linear_apply,basis,EuclideanSpace.single_apply]

theorem expansion (L : Velocity →L[ℝ] ℝ) (w : Velocity) :
    L w = ∑ i, w i * L (basis i) := by
  have he : (∑ i, w i • basis i) = w := by
    ext j
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ i, w i • basis i) = w j
    rw [map_sum]
    change (∑ i, (w i • basis i) j) = w j
    simp [basis,EuclideanSpace.single_apply]
  have h := congrArg L he
  simpa only [map_sum,map_smul,smul_eq_mul] using h.symm

theorem operator_bound {L : Velocity →L[ℝ] ℝ} {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ i, |L (basis i)| ≤ A) : ‖L‖ ≤ 3 * A := by
  refine L.opNorm_le_bound (by positivity) fun w => ?_
  rw [expansion]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => ‖w‖ * A) ?_).trans_eq ?_)
  · intro i _
    rw [norm_mul]
    exact mul_le_mul (PiLp.norm_apply_le w i) (by rw [Real.norm_eq_abs]; exact h i)
      (norm_nonneg _) (norm_nonneg _)
  simp [nsmul_eq_mul]
  ring

variable {f : Velocity → ℝ} {A : ℝ} {w : Velocity}

theorem first_difference (hf : Differentiable ℝ f) (ha : 0 ≤ A)
    (h : ∀ i x, ‖x‖ ≤ 1 → |partialD [i] f x| ≤ A) (hw : ‖w‖ ≤ 1) :
    |f w - f 0| ≤ 3 * A * ‖w‖ := by
  have hb (x : Velocity) (hx : x ∈ closedBall (0 : Velocity) 1) : ‖fderiv ℝ f x‖ ≤ 3*A :=
    operator_bound ha (fun i => h i x (by simpa using hx))
  have he := (convex_closedBall 0 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf x) hb (mem_closedBall_self zero_le_one) (by simpa using hw : w ∈ closedBall 0 1)
  simpa only [sub_zero,Real.norm_eq_abs] using he

theorem taylor (hf : ContDiff ℝ ∞ f) (ha : 0 ≤ A)
    (h : ∀ i j x, ‖x‖ ≤ 1 → |partialD [j,i] f x| ≤ A) (hw : ‖w‖ ≤ 1) :
    |f w - f 0 - (∑ i, w i * partialD [i] f 0)| ≤ 9 * A * ‖w‖^2 := by
  have hb (x : Velocity) (hx : x ∈ closedBall (0 : Velocity) ‖w‖) :
      ‖fderiv ℝ f x - fderiv ℝ f 0‖ ≤ 3 * (3*A*‖w‖) := by
    have hx' : ‖x‖ ≤ ‖w‖ := by simpa using hx
    refine operator_bound (by positivity) fun i => ?_
    have hi := (HigherBernstein.smooth hf [i]).differentiable (by simp)
    exact (first_difference hi ha (h i) (hx'.trans hw)).trans
      (mul_le_mul_of_nonneg_left hx' (by positivity))
  have he := (convex_closedBall 0 ‖w‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => hf.differentiable (by simp) x) hb (mem_closedBall_self (norm_nonneg _))
    (by simp : w ∈ closedBall 0 ‖w‖)
  rw [sub_zero,Real.norm_eq_abs,expansion] at he
  exact he.trans_eq (by ring)

end FengWangKac.Sharp.Common
