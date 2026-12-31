import FengWangKac.BoltzmannHSUeIndices

/-! # Uniform estimates for all mixed terms in a differentiated collision -/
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

def bulkTerm (M : ℝ) (X : Spin) (w : Velocity) :=
  36*M^2*(spinWeight X * tail 8 w)

theorem bulkTerm_nonneg (M : ℝ) (X : Spin) (w : Velocity) : 0 ≤ bulkTerm M X w :=
  mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans (spinWeight_one _)) (tail_pos _ _).le)

theorem Holder.cross_bound (hf : Holder 8 α M (d+2) f)
    (ha : α ∈ Icc (0:ℝ) 1) (hh : h ∈ Ioc (0:ℝ) 1)
    (hy : Fits ys h) (hz : Fits zs h) (he : ys.length+zs.length = d+2+2)
    (hj : 1 ≤ zs.length) (hγ : VerySoft γ) (hs : FoldAngle s)
    (hν : ν₀ ∈ Ioo (0:ℝ) 2) (X : Spin) (v w : Velocity) :
    |branch ys (Third.mirror γ s X f) v * branch zs f w| ≤
      bulkTerm (budget 8 (d+2) M) X w * (weight ν₀ s * h^(target d α ν₀)) := by
  let K := budget 8 (d+2) M
  have hK := budget_nonneg 8 (d+2) hf.nonneg
  have h₀ := hh.1
  have h₁ : ys.length ≤ d+2+2 := by omega
  have h₂ : zs.length ≤ d+2+2 := by omega
  have hw := hf.length_bound ha hh hz h₂ w
  have hv := hf.mirror ha hh hy h₁ hγ hs X v
  have hB := bulkTerm_nonneg K X w
  let Y := |branch ys (Third.mirror γ s X f) v * branch zs f w|
  have h₃ : Y ≤ bulkTerm K X w * (s^2*h^(rate d α ys.length+rate (d+2) α zs.length)) := by
    rw [Real.rpow_add hh.1]
    unfold Y
    rw [abs_mul]
    exact (mul_le_mul hv hw (abs_nonneg _) ((abs_nonneg _).trans hv)).trans_eq
      (by unfold bulkTerm K; ring)
  rcases eq_or_lt_of_le hj with hi|hi
  · have h₄ : Y ≤ bulkTerm K X w * h^(rate (d+2) α ys.length + rate (d+2) α zs.length) := by
      have ht := hf.uniform ha hh hy h₁
      have hh' := Third.mirror_uniform ht hγ hs X v
      rw [← mirror_branch] at hh'
      unfold Y
      rw [abs_mul,Real.rpow_add hh.1]
      refine (mul_le_mul hh' hw (abs_nonneg _) ((abs_nonneg _).trans hh')).trans ?_
      have he' := tail_pos 8 w
      have h₅ : (6:ℝ) ≤ 36*spinWeight X := by linarith [spinWeight_one X]
      have ht' := mul_le_mul_of_nonneg_right h₅ (show 0 ≤ K^2*h^(rate (d+2) α ys.length)*
        h^(rate (d+2) α zs.length)*tail 8 w by positivity)
      unfold bulkTerm K at *
      linarith only [ht']
    rw [rate_high ha.2 (show d < ys.length by omega),
      rate_low ha.1 (show zs.length ≤ d+2 by omega),← hi,Nat.cast_one] at h₃
    rw [rate_high ha.2 (show d+2 < ys.length by omega),
      rate_low ha.1 (show zs.length ≤ d+2 by omega),← hi,Nat.cast_one] at h₄
    have hu := le_min h₃ h₄
    rw [← mul_min_of_nonneg _ _ hB] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (power_one hh hs hν _ _) hB)
  exact h₃.trans (mul_le_mul_of_nonneg_left
    (power_weight hh hs hν (count_two ha he hi)) hB)

theorem Holder.product (hf : Holder 8 α M (d+2) f)
    (ha : α ∈ Icc (0:ℝ) 1) (hh : h ∈ Ioc (0:ℝ) 1)
    (hγ : VerySoft γ) (hs : FoldAngle s) (hν : ν₀ ∈ Ioo (0:ℝ) 2)
    (X : Spin) (v : Velocity) :
    Rule (Third.mirror γ s X f) (fun w => f (partner w X)) v h
      (bulkTerm (budget 8 (d+2) M) X (partner v X) * (weight ν₀ s*h^(target d α ν₀)))
      (d+2+2) 1 := by
  intro ys zs hy hz he hj w
  simp only [partner,branch_pair]
  exact hf.cross_bound ha hh hy hz he hj hγ hs hν X w _

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
