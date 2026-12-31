import FengWangKac.BoltzmannHSUcInitial

/-! # Gaussian bounds for mixed differences without assuming a classical Hessian -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

open Decay

def gaussianCost (C a : ℝ) := C * exp a * polynomialPrice (a/4) 2

theorem gaussian_near (h : LogSlice f c C a A L) (hx : ‖x‖ ≤ 1) (v : Velocity) :
    f (v+x) * bracket v ^ 2 ≤ bell (gaussianCost C a) (a/4) v := by
  have hc := h.bounds.upper_pos
  have ha := h.bounds.decay
  have he : ‖v‖^2 ≤ 2*(‖v+x‖^2 + 1) := by
    have hv := norm_sub_le (v+x) x
    rw [add_sub_cancel_right] at hv
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hv.trans (add_le_add le_rfl hx)) 2,
      sq_nonneg (‖v+x‖-1)]
  have hm : exp (-a * ‖v+x‖^2) ≤ exp a * exp (-(a/4)*‖v‖^2) * exp (-(a/4)*‖v‖^2) := by
    rw [← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left he ha.le])
  have hp : exp (-(a/4)*‖v‖^2) * bracket v^2 ≤ polynomialPrice (a/4) 2 := by
    have hs := polynomial_bound (show 0 < a/4 by positivity) 2 v
    rwa [tail,← div_eq_mul_inv,le_div_iff₀ (pow_pos (bracket_pos _) _)] at hs
  refine (mul_le_mul_of_nonneg_right ((h.bounds.upper _).trans
    (mul_le_mul_of_nonneg_left hm hc.le)) (sq_nonneg _)).trans ?_
  unfold bell gaussianCost
  linarith only [mul_le_mul_of_nonneg_left hp
    (show 0 ≤ C * exp a * exp (-(a/4)*‖v‖^2) by positivity)]

theorem first_near (h : LogSlice f c C a A L) (hx : ‖x‖ ≤ 1) (v : Velocity) :
    ‖fderiv ℝ f (v+x)‖ * bracket v ≤ 2*L * bell (gaussianCost C a) (a/4) v := by
  have hl := h.logControl.nonneg
  rw [density_derivative h.density.pos h.logControl.diff,norm_smul,
    Real.norm_of_nonneg (h.density.pos _).le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((h.logControl.first _).trans (mul_le_mul_of_nonneg_left
      (local_bracket hx v) hl)) (h.density.pos _).le) (bracket_pos v).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (gaussian_near h hx v)
    (show 0 ≤ 2*L by positivity)]

theorem first_increment (h : LogSlice f c C a A L) (hξ : ‖ξ‖ ≤ 1)
    (hp : p ∈ Ioc 0 1) (v : Velocity) :
    |inc (p • ξ) f v| * bracket v ≤ 2*L * bell (gaussianCost C a) (a/4) v * p := by
  obtain ⟨t,ht,hd⟩ := diff_mean (slice_c1 h) ξ hp.1 v
  have he : inc (p • ξ) f v = (fderiv ℝ f (v+t • ξ) ξ) * p :=
    (div_eq_iff hp.1.ne').mp hd
  rw [he,abs_mul,abs_of_pos hp.1,← Real.norm_eq_abs,mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (unit_apply _ hξ) (bracket_pos v).le).trans
      (first_near h ((displacement hξ ht.1.le).trans (ht.2.le.trans hp.2)) v)) hp.1.le

def gradientCost (C a L : ℝ) := (4*L^2+4*L) * gaussianCost C a

theorem gradient_increment (h : LogSlice f c C a A L) (hξ : ‖ξ‖ ≤ 1)
    (hp : p ∈ Ioc 0 1) (v : Velocity) :
    ‖inc (p • ξ) (fderiv ℝ f) v‖ ≤ bell (gradientCost C a L) (a/4) v * p := by
  have hl := h.logControl.nonneg
  have hx := displacement hξ hp.1.le
  have hy := hx.trans hp.2
  have he : inc (p • ξ) (fderiv ℝ f) v =
      inc (p • ξ) f v • fderiv ℝ (logDensity f) (v+p • ξ) +
      f v • inc (p • ξ) (fderiv ℝ (logDensity f)) v := by
    rw [density_derivative h.density.pos h.logControl.diff]
    simp only [inc,sub_smul,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (h.density.pos v).le,Real.norm_eq_abs]
  have h₁ := mul_le_mul_of_nonneg_left ((h.logControl.first (v+p • ξ)).trans
    (mul_le_mul_of_nonneg_left (local_bracket hy v) hl)) (abs_nonneg (inc (p • ξ) f v))
  have h₂ := mul_le_mul_of_nonneg_left ((local_log h.logControl hy v).trans
    (mul_le_mul_of_nonneg_left hx (by positivity))) (h.density.pos v).le
  have hg := gaussian_near h (show ‖(0:Velocity)‖ ≤ (1:ℝ) by simp) v
  rw [add_zero] at hg
  have h₃ := first_increment h hξ hp v
  have ht := hp.1
  unfold bell at hg h₃ ⊢
  unfold gradientCost
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*L by positivity),
    mul_le_mul_of_nonneg_right hg (show 0 ≤ 4*L*p by positivity)]

theorem gradientCost_nonneg (hC : 0 < C) (ha : 0 < a) (hl : 0 ≤ L) :
    0 ≤ gradientCost C a L := by
  have hp := polynomialPrice_pos (show 0 < a/4 by positivity) 2
  unfold gradientCost gaussianCost
  positivity

theorem bell_near (hC : 0 ≤ C) (ha : 0 < a) (hx : ‖x‖ ≤ 1) (v : Velocity) :
    bell C a (v+x) ≤ bell (C * exp a) (a/2) v := by
  have hv := norm_sub_le (v+x) x
  rw [add_sub_cancel_right] at hv
  have he : ‖v‖^2 ≤ 2*(‖v+x‖^2 + 1) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hv.trans (add_le_add le_rfl hx)) 2,
      sq_nonneg (‖v+x‖-1)]
  rw [bell,bell,mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left he ha.le])) hC

def mixedCost (C a L : ℝ) := gradientCost C a L * exp (a/4)

theorem mixed_gaussian (h : LogSlice f c C a A L) (hξ : ‖ξ‖ ≤ 1) (hη : ‖η‖ ≤ 1)
    (hp : p ∈ Ioc 0 1) (hq : q ∈ Ioc 0 1) (v : Velocity) :
    |mixed ξ η p q f v| ≤ bell (mixedCost C a L) (a/8) v := by
  have hc := slice_c1 h
  obtain ⟨t,ht,hd⟩ := diff_mean (diff_c1 hc ξ p) η hq.1 v
  have ha := h.bounds.decay
  have h₀ := gradientCost_nonneg h.bounds.upper_pos ha h.logControl.nonneg
  have h₁ := bell_near h₀ (a := a/4) (by positivity)
    ((displacement hη ht.1.le).trans (ht.2.le.trans hq.2)) v
  rw [show a/4/2 = a/8 by ring] at h₁
  rw [mixed_swap,mixed,hd,diff_derivative hc,diff,abs_div,abs_of_pos hp.1,div_le_iff₀ hp.1,
    ← Real.norm_eq_abs]
  refine le_trans (unit_apply (inc (p • ξ) (fderiv ℝ f) (v+t • η)) hη) ?_
  exact (gradient_increment h hξ hp _).trans (mul_le_mul_of_nonneg_right h₁ hp.1.le)

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
