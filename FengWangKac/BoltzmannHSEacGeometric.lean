import FengWangKac.BoltzmannHSEacHardy

/-! # A telescoping bound valid for any initial dyadic radius -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {d : ℝ} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α μ e₀ R₀ : ℝ}
variable {F G' : Velocity → ℝ → ℝ} {ξ : ℕ → Velocity}

def offset (α : ℝ) : ℝ := 1-2^(-α)

theorem offset_pos (hα : 0 < α) : 0 < offset α :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

def low (α r : ℝ) := (min 1 r)^α / offset α

def high (α d r : ℝ) := (max d (2*r))^(-α) / offset α

theorem low_mono (hα : 0 < α) (hr : 0 < r) :
    low α (r/2) ≤ low α r := by
  unfold low
  have := offset_pos hα
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity)
    (min_le_min le_rfl (by linarith)) hα.le) (by positivity)

theorem low_step (hα : 0 < α) (hr : 0 < r) (hs : r ≤ 1) :
    low α r-low α (r/2) = r^α := by
  rw [low,low,min_eq_right hs,min_eq_right (by linarith : r/2 ≤ 1),
    Real.div_rpow hr.le (by norm_num),← sub_div, div_eq_iff (offset_pos hα).ne',offset,
    Real.rpow_neg (by norm_num)]
  ring

theorem high_mono (hα : 0 < α) (hd : 0 < d) (hr : 0 < r) :
    high α d r ≤ high α d (r/2) := by
  unfold high
  have := offset_pos hα
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos
    (by positivity) (max_le_max le_rfl (by linarith)) (by linarith)) (by positivity)

theorem high_step (hα : 0 < α) (hd : 0 < d) (hr : d ≤ r) :
    high α d (r/2)-high α d r = r^(-α) := by
  rw [high,high,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    max_eq_right hr,max_eq_right (by linarith : d ≤ 2*r),
    Real.mul_rpow (by norm_num) (hd.trans_le hr).le,
    ← sub_div,div_eq_iff (offset_pos hα).ne',offset]
  ring

def baseFee (K α d r : ℝ) :=
  (low (1-α) r-low (1-α) (r/2))+K*(high α d (r/2)-high α d r)

theorem base_sum (hK : 0 ≤ K) (hα : 0 < α) (hu : α < 1) (hd : 0 < d)
    (hs : 0 < s) (n : ℕ) :
    (∑ i ∈ Finset.range n, baseFee K α d (scale s i)) ≤
      1/offset (1-α) + K*(d^(-α)/offset α) := by
  have ht : (∑ i ∈ Finset.range n, baseFee K α d (scale s i)) =
      (low (1-α) s-low (1-α) (scale s n)) + K*(high α d (scale s n)-high α d s) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,baseFee,
        show scale s (n+1) = scale s n/2 by linarith [scale_succ s n]]
      ring
  rw [ht]
  have ho := offset_pos (sub_pos.mpr hu)
  have hp := offset_pos hα
  have hx := scale_pos hs n
  refine add_le_add ((sub_le_self _ ?_).trans ?_)
    (mul_le_mul_of_nonneg_left ((sub_le_self _ ?_).trans ?_) hK)
  · unfold low
    positivity
  · exact div_le_div_of_nonneg_right (Real.rpow_le_one (by positivity)
      (min_le_left _ _) (sub_nonneg.mpr hu.le)) ho.le
  · unfold high
    positivity
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hd (le_max_left _ _)
    (neg_nonpos.mpr hα.le)) hp.le

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
