import FengWangKac.BoltzmannHSEaaPotential

/-! # Both dyadic inequalities for general nonnegative functions -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}

open Clipped

def costAt (g : Velocity → ℝ) (x : Velocity) (α r : ℝ) (v : Velocity) :=
  r^(-α)*(closedBall x r).indicator g v

def powerSum (g : Velocity → ℝ) (x : Velocity) (α s : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (scale s i)^(-α) * (∫ v in closedBall x (scale s i), g v)

theorem lower_profile (hg : ∀ v, 0 ≤ g v) (hα : 0 < α) (hs : 0 < s) (x v : Velocity)
    (n : ℕ) :
    (1-(2:ℝ)^(-α)) * (∑ i ∈ Finset.range n, costAt g x α (scale s i) v) ≤
      g v * (profile α (scale s n) (v-x)-profile α (2*s) (v-x)) := by
  have he : ∀ n : ℕ, let r := 2*scale s n
    (1-(2:ℝ)^(-α)) * (∑ i ∈ Finset.range n, costAt g x α (scale s i) v) ≤
      g v * (profile α r (v-x)-profile α (2*s) (v-x)) := by
    intro n
    dsimp only
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,mul_add,scale_succ]
      exact (add_le_add ih (lower_step hg hα (scale_pos hs n) x v)).trans_eq (by ring)
  refine (he n).trans (mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (hg _))
  exact profile_anti hα (scale_pos hs n) (by linarith [scale_pos hs n]) _

theorem upper_profile (hg : ∀ v, 0 ≤ g v) (hα : 0 < α) (hs : 0 < s) (x v : Velocity)
    (n : ℕ) :
    g v * (profile α (scale s n) (v-x)-profile α s (v-x)) ≤
      (2:ℝ)^α * (∑ i ∈ Finset.range n, costAt g x α (scale s i) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,show scale s (n+1) = scale s n/2 by linarith [scale_succ s n]]
    exact le_trans (le_of_eq (by ring)) (add_le_add ih (upper_step hg hα (scale_pos hs n) x v))

theorem profiles (hg : ∀ v, 0 ≤ g v) (hi : Integrable g)
    (hα : 0 < α) (hs : 0 < s) (x : Velocity) (n : ℕ) :
    (1-(2:ℝ)^(-α)) * powerSum g x α s n ≤
      (2:ℝ)^(α/2)*(∫ v, weighted g x (α/2) (scale s n) v) ∧
    (∫ v, weighted g x (α/2) (scale s n) v) ≤
      s^(-α)*(∫ v, g v) + (2:ℝ)^α*powerSum g x α s n := by
  have ht (i : ℕ) (_ : i ∈ Finset.range n) : Integrable (costAt g x α (scale s i)) :=
    (hi.indicator measurableSet_closedBall).const_mul _
  have he : powerSum g x α s n =
      ∫ v, ∑ i ∈ Finset.range n, costAt g x α (scale s i) v := by
    rw [integral_finset_sum _ ht]
    simp only [costAt,integral_const_mul,integral_indicator measurableSet_closedBall,powerSum]
  have hi' := integrable_finset_sum _ ht
  have hj := weighted_int hg hi (scale_pos hs n) (half_pos hα) x
  rw [he,← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) (hi'.const_mul _)]
  constructor
  · refine integral_mono (hi'.const_mul _) (hj.const_mul _) fun v => ?_
    refine (lower_profile hg hα hs x v n).trans ?_
    rw [weighted,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ (profile_nonneg _ _ _)).trans
      (comparison hα (scale_pos hs n) _).2) (hg _)
  refine integral_mono hj ((hi.const_mul _).add'' (hi'.const_mul _)) fun v => ?_
  refine (mul_le_mul_of_nonneg_left (comparison hα (scale_pos hs n) (v-x)).1 (hg _)).trans ?_
  linarith only [upper_profile hg hα hs x v n,
    mul_le_mul_of_nonneg_left (profile_ceiling hα hs (v-x)) (hg v)]

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
