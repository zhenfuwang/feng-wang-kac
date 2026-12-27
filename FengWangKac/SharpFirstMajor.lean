import FengWangKac.SharpFirstExhaust
import FengWangKac.SharpFirstGradient
import FengWangKac.BernsteinProduct

/-! # Common velocity weights for removing the entropy cutoffs -/

noncomputable section
open Real
open scoped ContDiff
namespace FengWangKac.Sharp.First

variable {g f : Velocity → ℝ} {B : ℝ}

def major (B : ℝ) (g f : Velocity → ℝ) (v : Velocity) :=
  8 * (‖phi g f v‖^4 + B^4 * (psi g f v)^4)

theorem major_nonneg (B : ℝ) (g f : Velocity → ℝ) (v : Velocity) : 0 ≤ major B g f v := by
  unfold major
  positivity

theorem add_fourth (x y : ℝ) : (x+y)^4 ≤ 8 * (x^4+y^4) := by
  have h : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith only [sq_nonneg (x-y)]
  have h' := pow_le_pow_left₀ (sq_nonneg _) h 2
  nlinarith only [h',sq_nonneg (x^2-y^2)]

theorem four_linear (x : ℝ) : x ≤ 1 + x^4 := by
  rcases le_total x 1 with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · exact (le_self_pow₀ h (by decide : 4 ≠ (0:ℕ))).trans (le_add_of_nonneg_left zero_le_one)

theorem major_measurable (B : ℝ) (hs : ContDiff ℝ ∞ g) (ht : ContDiff ℝ ∞ f)
    (hg : ∀ v, 0 ≤ g v) (hf : ∀ v, 0 < f v) : Measurable (major B g f) := by
  have h := psi_smooth hs ht hg hf
  have hφ : Continuous (phi g f) := by
    rw [← gradient_psi (hs.differentiable (by simp)) (ht.differentiable (by simp)) hg hf]
    exact (Bernstein.smooth_gradient h).continuous
  have hψ := h.continuous
  unfold major
  exact Continuous.measurable (by fun_prop)

theorem truncate_gradient {q : Velocity → ℝ} (hq : ContDiff ℝ ∞ q)
    (hB : ∀ m v, ‖gradient (cutoff m) v‖ ≤ B) (m : ℕ) (v : Velocity) :
    ‖gradient (fun w => cutoff m w * q w) v‖ ≤ ‖gradient q v‖ + B * |q v| := by
  rw [velocity_gradient_mul ((cutoff_smooth m).differentiable (by simp) v)
    (hq.differentiable (by simp) v)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ cutoff m v from fluxCutoff_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (fluxCutoff_le_one _ _)
  · rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _ _) (abs_nonneg _)

theorem truncate_limit {q : Velocity → ℝ} (hq : ContDiff ℝ ∞ q) (v : Velocity) :
    ∀ᶠ m in Filter.atTop, gradient (fun w => cutoff m w * q w) v = gradient q v := by
  filter_upwards [cutoff_eventually v] with m hm
  rw [velocity_gradient_mul ((cutoff_smooth m).differentiable (by simp) v)
    (hq.differentiable (by simp) v),hm.1,hm.2,one_smul,smul_zero,add_zero]

theorem truncate_psi (hs : ContDiff ℝ ∞ g) (ht : ContDiff ℝ ∞ f)
    (hg : ∀ v, 0 ≤ g v) (hf : ∀ v, 0 < f v)
    (hB : ∀ m v, ‖gradient (cutoff m) v‖ ≤ B) (m : ℕ) (v : Velocity) :
    ‖gradient (fun w => cutoff m w * psi g f w) v‖^4 ≤ major B g f v := by
  have hp := truncate_gradient (psi_smooth hs ht hg hf) hB m v
  rw [gradient_psi (hs.differentiable (by simp)) (ht.differentiable (by simp)) hg hf] at hp
  refine (pow_le_pow_left₀ (norm_nonneg _) hp 4).trans ((add_fourth _ _).trans_eq ?_)
  rw [mul_pow,Even.pow_abs (by decide : Even 4)]
  rfl

theorem truncate_theta (hs : ContDiff ℝ ∞ g) (ht : ContDiff ℝ ∞ f)
    (hg : ∀ v, 0 ≤ g v) (hf : ∀ v, 0 < f v) (hb : 0 ≤ B)
    (hB : ∀ m v, ‖gradient (cutoff m) v‖ ≤ B) (m : ℕ) (v : Velocity) :
    ‖gradient (fun w => cutoff m w * theta g f w) v‖ * f v ≤
      (2 + B + major B g f v) * (g v + f v) := by
  have hp := truncate_gradient (theta_smooth hs ht hg hf) hB m v
  have hr := div_nonneg (hg v) (hf v).le
  rw [gradient_theta hs ht hg hf,norm_smul,norm_neg,Real.norm_of_nonneg hr] at hp
  have hw : |theta g f v| ≤ |psi g f v| + 1 + g v / f v := by
    unfold theta offset psi
    refine (abs_sub _ _).trans (add_le_add ?_ (abs_of_nonneg hr).le)
    simpa using abs_add_le (slope (g v) (f v)) 1
  let a := ‖phi g f v‖
  let b := B * |psi g f v|
  have hu : a + b ≤ 2 + major B g f v := by
    have hh := four_linear (a+b)
    have ht' := add_fourth a b
    unfold b at ht'
    rw [mul_pow,Even.pow_abs (by decide : Even 4)] at ht'
    exact hh.trans (add_le_add (by norm_num) ht')
  refine (mul_le_mul_of_nonneg_right (hp.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hw hb))) (hf v).le).trans ?_
  have he : g v / f v * f v = g v := div_mul_cancel₀ _ (hf v).ne'
  have ha : 0 ≤ a := norm_nonneg _
  have hq : 0 ≤ b := mul_nonneg hb (abs_nonneg _)
  have hl := mul_le_mul_of_nonneg_right hu (add_nonneg (hg v) (hf v).le)
  unfold a b at hl
  unfold a at ha
  unfold b at hq
  linarith only [hl,mul_nonneg ha (hf v).le,mul_nonneg hq (hg v),
    congrArg (fun x => x * ‖phi g f v‖) he,congrArg (fun x => B * x) he]

end FengWangKac.Sharp.First
