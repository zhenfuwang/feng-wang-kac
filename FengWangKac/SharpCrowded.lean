import FengWangKac.FluxTailMoment
import FengWangKac.LargeNumbersFlux

/-!
# Labels with too much energy in their velocity range

A label at scale x is exceptional if the energy of the labels above
x/2 exceeds D N / x. The smallest exceptional scale controls the
total energy of all exceptional labels. We round that scale down to
an integer to reduce the exponential moment to a finite geometric sum.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped Classical

namespace FengWangKac.Sharp

variable {N : ℕ} {D K b : ℝ}

def crowded (D : ℝ) (V : Configuration N) (i : Fin N) : Prop :=
  D * N < bracket (V i) * velocityTailSum (bracket (V i) / 2) V

def crowdedEnergy (D : ℝ) (V : Configuration N) :=
  ∑ i, if crowded D V i then bracket (V i) ^ 2 else 0

theorem crowdedEnergy_nonneg (D : ℝ) (V : Configuration N) : 0 ≤ crowdedEnergy D V :=
  sum_nonneg fun i _ => by split <;> positivity

theorem crowdedEnergy_le (D : ℝ) (V : Configuration N) : crowdedEnergy D V ≤ energy V := by
  refine sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  · exact sq_nonneg _

theorem measurableSet_crowded (D : ℝ) (i : Fin N) :
    MeasurableSet {V : Configuration N | crowded D V i} := by
  have hb (j : Fin N) : Measurable (fun V : Configuration N => bracket (V j)) :=
    (show Continuous bracket by unfold bracket; fun_prop).measurable.comp (measurable_pi_apply j)
  exact measurableSet_lt measurable_const ((hb i).mul (Finset.measurable_sum _ fun j _ =>
    Measurable.ite (measurableSet_lt ((hb i).div_const 2) (hb j))
      ((hb j).pow_const _) measurable_const))

theorem measurable_crowdedEnergy (D : ℝ) :
    Measurable (crowdedEnergy (N := N) D) := by
  refine measurable_sum _ fun i _ => Measurable.ite (measurableSet_crowded D i) ?_ measurable_const
  simp only [bracket_sq]
  fun_prop

def levelCost (D b : ℝ) (m : ℕ) (V : Configuration N) :=
  3*b * velocityTailSum ((m:ℝ)/2) V - b * D * N / (m + 1) - b*m

theorem level_witness (hb : 0 < b) {V : Configuration N} (hs : V ∈ lowEnergy K N)
    (he : ∃ i, crowded D V i) :
    ∃ m ∈ range (⌊K*N⌋₊ + 1), b * crowdedEnergy D V ≤ levelCost D b m V := by
  let S := univ.filter (crowded D V)
  obtain ⟨i,hi,hsml⟩ := S.exists_min_image (fun j => bracket (V j))
    (by obtain ⟨j,hj⟩ := he; exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  let x := bracket (V i)
  let m := ⌊x⌋₊
  let R := (m:ℝ) / 2
  have hx : 1 ≤ x := bracket_ge_one _
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hm : (m:ℝ) ≤ x := Nat.floor_le hx'.le
  have hr : R < x := by unfold R; linarith
  have he' : x ^ 2 ≤ energy V := single_le_sum (f := fun j => bracket (V j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  have hv : x ≤ K * N := le_trans (le_self_pow₀ hx (by decide : 2 ≠ 0)) (he'.trans hs)
  refine ⟨m,mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hv)),?_⟩
  have ht : crowdedEnergy D V ≤ velocityTailSum R V := by
    refine sum_le_sum fun j _ => ?_
    split_ifs with hj
    · rw [velocityTailEnergy,if_pos (hr.trans_le (hsml j (mem_filter.mpr ⟨mem_univ _,hj⟩)))]
    · exact velocityTailEnergy_nonneg _ _
  have hg : x^2 ≤ crowdedEnergy D V := by
    unfold crowdedEnergy
    refine le_trans ?_ (single_le_sum (fun j _ => ?_) (mem_univ i))
    · rw [if_pos (mem_filter.mp hi).2]
    · split <;> positivity
  have hR : velocityTailSum (x/2) V ≤ velocityTailSum R V := by
    refine sum_le_sum fun j _ => ?_
    unfold velocityTailEnergy R
    split_ifs <;> first | exact le_rfl | exact sq_nonneg _ | linarith
  have hD : D * N < x * velocityTailSum (x/2) V := (mem_filter.mp hi).2
  have hsmall : b * D * N / (m + 1) ≤ b * velocityTailSum R V := by
    rw [div_le_iff₀ (by positivity),mul_assoc b D, mul_assoc b]
    apply mul_le_mul_of_nonneg_left _ hb.le
    rw [mul_comm (velocityTailSum R V)]
    exact hD.le.trans (mul_le_mul (Nat.lt_floor_add_one x).le hR
      (velocityTailSum_nonneg _ _) (by positivity))
  have hmx := hm.trans ((le_self_pow₀ hx (by decide : 2 ≠ 0)).trans (hg.trans ht))
  change b * crowdedEnergy D V ≤ 3*b * velocityTailSum R V - b*D*N/(m+1) - b*m
  linarith only [hsmall,mul_le_mul_of_nonneg_left hmx hb.le,mul_le_mul_of_nonneg_left ht hb.le]

end FengWangKac.Sharp
