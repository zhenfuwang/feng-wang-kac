import FengWangKac.SharpSmoothRatio
import FengWangKac.SharpSmoothDivergence

/-!
# Covariance estimates for smoothed products

A local oscillation bound for each factor controls the covariance.
The centering constants may depend on the center of the averaging
ball. For the second density derivative we center it at zero.
-/

noncomputable section
open MeasureTheory Real Metric Set

namespace FengWangKac.Sharp

variable {g f : Velocity → ℝ} {A B h G H : ℝ} {v : Velocity}

theorem smooth_covariance (hg : Continuous g) (hf : Continuous f)
    (hh : 0 < h) (v : Velocity) (a b : ℝ) (hA : 0 ≤ A)
    (h₁ : ∀ w ∈ closedBall v h, |g w - a| ≤ A)
    (h₂ : ∀ w ∈ closedBall v h, |f w - b| ≤ B) :
    |smooth h (fun w => g w * f w) v - smooth h g v * smooth h f v| ≤ 2 * A * B := by
  have hm (y : Velocity) (hy : ‖y‖ ≤ 1) : v - h • y ∈ closedBall v h := by
    rw [mem_closedBall,dist_eq_norm]
    exact shift_le hh _ _ hy
  have h₃ := smooth_dist_le hg h v a A (fun y hy => by rw [Real.norm_eq_abs]; exact h₁ _ (hm y hy))
  have h₄ := smooth_dist_le hf h v b B (fun y hy => by rw [Real.norm_eq_abs]; exact h₂ _ (hm y hy))
  rw [Real.norm_eq_abs] at h₃ h₄
  let J := fun w => (g w - a) * (f w - b)
  have hJ : Continuous J := (hg.sub continuous_const).mul (hf.sub continuous_const)
  have h₅ := smooth_dist_le hJ h v 0 (A*B) (fun y hy => by
    rw [sub_zero,Real.norm_eq_abs]
    dsimp only [J]
    rw [abs_mul]
    exact mul_le_mul (h₁ _ (hm y hy)) (h₂ _ (hm y hy)) (abs_nonneg _) hA)
  rw [sub_zero,Real.norm_eq_abs] at h₅
  have he : smooth h J v =
      smooth h (fun w => g w * f w) v - b * smooth h g v - a * smooth h f v + a*b := by
    unfold smooth
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_sub (smooth_integrable (hg.mul hf) h v) ((smooth_integrable hg h v).const_mul b),
      ← integral_sub ((smooth_integrable (hg.mul hf) h v).sub'
        ((smooth_integrable hg h v).const_mul b)) ((smooth_integrable hf h v).const_mul a)]
    have hz : (∫ y, kernel y * (a*b)) = a*b := by rw [integral_mul_const,kernel_mass,one_mul]
    conv_rhs => rhs; rw [← hz]
    rw [← integral_add (((smooth_integrable (hg.mul hf) h v).sub'
      ((smooth_integrable hg h v).const_mul b)).sub' ((smooth_integrable hf h v).const_mul a))
      (kernel_integrable.mul_const (a*b))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [J,smul_eq_mul]
    ring
  have he' : smooth h (fun w => g w * f w) v - smooth h g v * smooth h f v =
      smooth h J v - (smooth h g v - a) * (smooth h f v - b) := by rw [he]; ring
  rw [he']
  refine (abs_sub _ _).trans (le_trans (add_le_add h₅ ?_) (show A * B + A * B ≤ 2 * A * B by linarith))
  rw [abs_mul]
  exact mul_le_mul h₃ h₄ (abs_nonneg _) hA

theorem density_near_gradient (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hh : 0 < h) (hh' : h ≤ 1) {w : Velocity}
    (hw : w ∈ closedBall v h) :
    |f w - f v| ≤ f v * shiftFactor G h v * (2 * G * bracket v) * h := by
  have hG := hb.gradient_nonneg
  have hv := hp v
  have hs := shiftFactor_pos G h v
  have hx := bracket_pos v
  have hc (x) (hy : x ∈ closedBall v h) :
      ‖fderiv ℝ f x‖ ≤ f v * shiftFactor G h v * (2 * G * bracket v) := by
    have he' : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := (InnerProductSpace.toDual ℝ Velocity).symm.norm_map _
    rw [← he',mul_comm 2 G,mul_assoc G]
    exact (density_gradient hd hp hb x).trans (mul_le_mul
      (density_near hd hp hb hh hh' hy).2
      (mul_le_mul_of_nonneg_left (bracket_near hh' hy) hG)
      (mul_nonneg hG (bracket_pos _).le) (by positivity))
  have hm := (convex_closedBall v h).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hd x) hc (mem_closedBall_self hh.le) hw
  rw [mem_closedBall,dist_eq_norm] at hw
  rw [← Real.norm_eq_abs]
  exact hm.trans (mul_le_mul_of_nonneg_left hw (by positivity))

end FengWangKac.Sharp
