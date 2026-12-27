import FengWangKac.BoltzmannMatchingRecursion

/-! # Probabilities of occupying one or both labels of an observed pair -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}

def occupied (I : Finset (Fin n)) (w : Fin n × Fin n → ℝ) (i : Fin n) :=
  (partition I w - partition (I.erase i) w) / partition I w

theorem occupied_bounds (hw : ∀ e, 0 ≤ w e) (I : Finset (Fin n)) (i : Fin n) :
    occupied I w i ∈ Icc (0:ℝ) 1 := by
  have hp := one_pos.trans_le (one_le I hw)
  exact ⟨div_nonneg (sub_nonneg.mpr (partition_mono hw (erase_subset _ _))) hp.le,
    (div_le_one hp).mpr (sub_le_self _ (zero_le_one.trans (one_le _ hw)))⟩

theorem occupied_mass (I : Finset (Fin n)) (w : Fin n × Fin n → ℝ) (i : Fin n) :
    partition I w - partition (I.erase i) w =
      ∑ M ∈ family I, if i ∈ vertices M then ∏ e ∈ M, w e else 0 := by
  rw [← free_mass,partition,← sum_sub_distrib]
  exact sum_congr rfl fun M _ => by by_cases h : i ∈ vertices M <;> simp [h]

theorem occupied_union (hw : ∀ e, 0 ≤ w e) (I : Finset (Fin n)) (i j : Fin n) :
    1 - partition ((I.erase i).erase j) w / partition I w ≤
      occupied I w i + occupied I w j := by
  have hp := one_pos.trans_le (one_le I hw)
  have he : partition (I.erase i) w - partition ((I.erase i).erase j) w ≤
      partition I w - partition (I.erase j) w := by
    rw [occupied_mass,occupied_mass]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun M _ _ => ?_)
    · exact fun M hM => mem_family.mpr ((mem_family.mp hM).mono (erase_subset _ _))
    split
    · exact prod_nonneg (fun _ _ => hw _)
    exact le_rfl
  rw [occupied,occupied,← add_div,← div_self hp.ne',← sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [he]) hp.le

theorem occupied_total (I : Finset (Fin n)) (w : Fin n × Fin n → ℝ) :
    (∑ i, occupied I w i) =
    (∑ M ∈ family I, (2*(M.card:ℝ)) * ∏ e ∈ M, w e) / partition I w := by
  simp_rw [occupied,occupied_mass,← Finset.sum_div]
  rw [sum_comm]
  apply congrArg (· / _)
  refine sum_congr rfl fun M hM => ?_
  rw [← sum_filter,show (Finset.univ.filter (fun i => i ∈ vertices M)) = vertices M by ext; simp,
    sum_const,(mem_family.mp hM).count,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]

end Matching

end FengWangKac.Boltzmann
