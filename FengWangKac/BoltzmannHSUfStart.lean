import FengWangKac.BoltzmannHSUfLadder

/-! # Weighted Lipschitz control of the first derivatives from the logarithmic hypotheses -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

def startPrice (C a L : ℝ) (j : ℕ) := 1 + |firstPrice C a L j| + |incrementPrice C a L j|

theorem startPrice_pos (C a L : ℝ) (j : ℕ) : 0 < startPrice C a L j := by
  unfold startPrice
  positivity

theorem start (hf : LogSlice f c C a A L) (j : ℕ) :
    Holder j 1 (startPrice C a L j) 1 f := by
  have hi := slice_first hf j
  have hM : firstPrice C a L j ≤ startPrice C a L j := by
    unfold startPrice
    linarith [le_abs_self (firstPrice C a L j),abs_nonneg (incrementPrice C a L j)]
  have hu := hi.mono hM
  refine ⟨fun v => by rw [← Real.norm_eq_abs]; exact hu.value v,slice_c1 hf,?_⟩
  intro ξ hξ
  refine ⟨fun v => ?_,hu.derivative.continuous.clm_apply continuous_const,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (unit_apply _ hξ).trans (hu.derivative.value v)
  intro h x hh hx v
  have hj := (slice_increments hf (hx.trans hh.2) j).derivative.value v
  rw [inc_derivative _ hi.smooth] at hj
  have he : incrementPrice C a L j ≤ startPrice C a L j := by
    unfold startPrice
    linarith [le_abs_self (incrementPrice C a L j),abs_nonneg (firstPrice C a L j)]
  have hp := startPrice_pos C a L j
  rw [Real.rpow_one,← Real.norm_eq_abs]
  exact (unit_apply (inc x (fderiv ℝ f) v) hξ).trans (hj.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul he hx (norm_nonneg _) hp.le) (tail_pos _ _).le))

theorem start_transfer (hf : Holder (n+(k*1+k)) 1 M 1 f)
    (hg : Gain 3 (2+α) B f) (hα : 0 < α) (hB : 0 ≤ B)
    (hk : ((k*1+k:ℕ):ℝ) ≤ n*(α/2)) :
    Holder k (α/2/2) (nextPrice n k M (B+4*(1:ℕ)*M) (α/2)) 2 f := by
  have he : 2+α = order 1 1 + gain (8*α) := by unfold order gain; norm_num
  rw [he] at hg
  exact hf.raise hg (by positivity) le_rfl hB (by decide) (half_pos hα)
    (by unfold improved stepSize gain; norm_num) hk

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
