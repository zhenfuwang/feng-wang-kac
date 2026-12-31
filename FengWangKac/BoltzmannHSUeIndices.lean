import FengWangKac.BoltzmannHSUeMirror

/-! # Combining the radial and angular powers in the product rule -/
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

def target (d : ℕ) (α ν₀ : ℝ) := order (d+2) α - ν₀/2

def weight (ν₀ s : ℝ) := s^2 + s^(Third.exponent ν₀)

theorem weight_pos (hs : FoldAngle s) (ν₀ : ℝ) : 0 < weight ν₀ s := by
  have hi := hs.1
  unfold weight
  positivity

theorem order_two (d : ℕ) (α : ℝ) : order (d+2) α = order d α + 2 := by
  unfold order
  push_cast
  ring

theorem count_two (ha : α ∈ Icc (0:ℝ) 1) (he : i+j = d+2+2) (hj : 2 ≤ j) :
    order (d+2) α ≤ rate d α i + rate (d+2) α j := by
  rw [order_two,rate,rate,order_two]
  all_goals
    have hk : (i:ℝ) + j = (d:ℝ)+2+2 := by exact_mod_cast he
    have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
    have hd := Nat.cast_nonneg (α := ℝ) d
    have hi := Nat.cast_nonneg (α := ℝ) i
    unfold order
    simp only [min_def]
    split_ifs <;> linarith [ha.1,ha.2]

theorem power_weight (hh : h ∈ Ioc (0:ℝ) 1) (hs : FoldAngle s)
    (hν : ν₀ ∈ Ioo (0:ℝ) 2) (hr : order (d+2) α ≤ r) :
    s^2*h^r ≤ weight ν₀ s * h^(target d α ν₀) := by
  have ht := hs.1
  exact mul_le_mul (le_add_of_nonneg_right (by positivity))
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
      (by unfold target; linarith [hν.1]))
    (Real.rpow_nonneg hh.1.le _) (weight_pos hs _).le

theorem power_one (hh : h ∈ Ioc (0:ℝ) 1) (hs : FoldAngle s)
    (hν : ν₀ ∈ Ioo (0:ℝ) 2) (d : ℕ) (α : ℝ) :
    min (s^2*h^(order d α + 1)) (h^(order (d+2) α + 1)) ≤
      weight ν₀ s * h^(target d α ν₀) := by
  obtain ⟨_,hp,hp'⟩ := exponent_range hν
  have he := min_bound hs.1 hh.1 ⟨zero_le_one.trans hp,hp'.le⟩
  have h₀ := hh.1
  have hw : h^(order (d+2) α + 1) = h^2*h^(order d α + 1) := by
    rw [order_two,← Real.rpow_two,← Real.rpow_add h₀]
    congr 1
    ring
  rw [hw,← min_mul_of_nonneg _ _ (by positivity)]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [mul_right_comm,← Real.rpow_add h₀,
    show 2-Third.exponent ν₀+(order d α+1) = target d α ν₀ by
      rw [target,order_two,Third.exponent]; ring,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
