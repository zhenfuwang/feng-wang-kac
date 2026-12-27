import FengWangKac.BoltzmannEntropyCost
import Mathlib.MeasureTheory.Integral.Prod

/-! # The log-sum inequality for a jump and an unchanged reference ratio -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {x y r X Y : ℝ} {u v : α → ℝ}

def logJump (x y r : ℝ) := x * log (y / x / r)

theorem logJump_scale (x y r : ℝ) (h : 0 < X) :
    logJump (X*x) (X*y) r = X * logJump x y r := by
  rw [logJump,logJump,mul_div_mul_left _ _ h.ne',mul_assoc]

theorem logJump_tangent (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < x → 0 < y)
    (hr : 0 < r) (hX : 0 < X) (hY : 0 < Y) :
    logJump x y r ≤ x * log (Y / X / r) + (X / Y) * y - x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,logJump,zero_mul,zero_mul,zero_add,sub_zero]
    exact mul_nonneg (div_pos hX hY).le hy
  have h' := hp h
  have he := log_le_sub_one_of_pos (show 0 < y / x / (Y / X) by positivity)
  rw [log_div (by positivity) (by positivity)] at he
  have hh := mul_le_mul_of_nonneg_left he h.le
  rw [logJump,log_div (by positivity) hr.ne',log_div (by positivity) hr.ne']
  rw [mul_sub x (_ / _ / _),show x * (y / x / (Y / X)) = X / Y * y by field_simp] at hh
  linarith only [hh]

theorem integral_positive_target (hu : Integrable u μ) (hv : Integrable v μ)
    (h₀ : ∀ᵐ z ∂μ, 0 ≤ u z) (h₁ : ∀ᵐ z ∂μ, 0 ≤ v z)
    (hp : ∀ᵐ z ∂μ, 0 < u z → 0 < v z) (h : 0 < ∫ z, u z ∂μ) :
    0 < ∫ z, v z ∂μ := by
  by_contra! hn
  have he := (integral_eq_zero_iff_of_nonneg_ae h₁ hv).mp
    (hn.antisymm (integral_nonneg_of_ae h₁))
  apply h.ne'
  apply (integral_eq_zero_iff_of_nonneg_ae h₀ hu).mpr
  filter_upwards [he,hp,h₀] with z hz hh hx
  exact le_antisymm (le_of_not_gt fun h' => (hh h').ne' hz) hx

theorem log_sum (hu : Integrable u μ) (hv : Integrable v μ)
    (h₀ : ∀ᵐ z ∂μ, 0 ≤ u z) (h₁ : ∀ᵐ z ∂μ, 0 ≤ v z)
    (hp : ∀ᵐ z ∂μ, 0 < u z → 0 < v z) (hr : 0 < r)
    (hi : Integrable (fun z => logJump (u z) (v z) r) μ) :
    (∫ z, logJump (u z) (v z) r ∂μ) ≤ logJump (∫ z, u z ∂μ) (∫ z, v z ∂μ) r := by
  let U := ∫ z, u z ∂μ
  let V := ∫ z, v z ∂μ
  rcases (integral_nonneg_of_ae h₀).eq_or_lt with h|h
  · have he := (integral_eq_zero_iff_of_nonneg_ae h₀ hu).mp h.symm
    rw [← h,logJump,zero_mul]
    apply integral_nonpos_of_ae
    filter_upwards [he] with z hz
    simp [logJump,show u z = 0 from hz]
  have h' := integral_positive_target hu hv h₀ h₁ hp h
  have hj := hu.mul_const (log (V / U / r))
  have hk := hv.const_mul (U / V)
  refine (integral_mono_ae hi ((hj.add'' hk).sub' hu) ?_).trans_eq ?_
  · filter_upwards [h₀,h₁,hp] with z hx hy hz using logJump_tangent hx hy hz hr h h'
  rw [integral_sub (hj.add'' hk) hu,integral_add hj hk,integral_mul_const,integral_const_mul]
  change U * log (V / U / r) + U / V * V - U = _
  rw [div_mul_cancel₀ _ h'.ne',add_sub_cancel_right]
  rfl

end FengWangKac.Boltzmann
