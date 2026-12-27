import FengWangKac.SharpFirstSmoothed
import FengWangKac.SharpBalanceDrift

/-! # The smoothed reference error at a radius with N h² at most one -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}


variable {h : ℝ}

theorem error_estimate (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1)
    (hn : 0 < N) (hr : (N:ℝ) * h^2 ≤ 1) :
    let C := comparisonScale l L G H
    Measurable (fluxError h f) ∧
    ∀ v, ‖fluxError h f v‖ ≤ C/N * exp ((2+C)*bracket v) := by
  intro C
  have hC : 0 < C := comparisonScale_pos _ _ _ _
  constructor
  · have hm := (d.averaged hh hh').diff.continuous.measurable
    have hx := (smooth_contDiff d.massFlux.continuous hh).continuous.measurable
    exact hm.inv.smul (hx.sub (d.averaged hh hh').massFlux.continuous.measurable)
  intro v
  have hv := bracket_pos v
  have h₁ : C * h^2 ≤ C/N := by
    rw [le_div_iff₀ (by positivity)]
    exact (show C*h^2*N = C*(N*h^2) by ring).trans_le (mul_le_of_le_one_right hC.le hr)
  have h₂ : bracket v^2 * exp (C*h*bracket v) ≤ exp ((2+C)*bracket v) := by
    have h₃ : bracket v ≤ exp (bracket v) :=
      (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    calc
      _ ≤ exp (bracket v)^2 * exp (C*bracket v) := by
        gcongr
        exact mul_le_of_le_one_right hC.le hh'
      _ = _ := by rw [← exp_nat_mul,← exp_add]; push_cast; rw [add_mul]
  refine (d.uniform_errors hh hh' v).1.trans ?_
  rw [mul_assoc]
  exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

end FengWangKac.Sharp.Balance
