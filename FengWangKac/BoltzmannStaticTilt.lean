import FengWangKac.BoltzmannPacketCloseGain
import FengWangKac.BoltzmannLowLaw

/-! # A symmetric two-hit tilt restricted to the invariant energy sector -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

def two (H : Set Velocity) (n : ℕ) :=
  {V : Configuration n | ∃ i j, i ≠ j ∧ V i ∈ H ∧ V j ∈ H}

def anyHit (H : Set Velocity) (n : ℕ) :=
  {V : Configuration n | ∃ i, V i ∈ H}

theorem two_subset (H : Set Velocity) (n : ℕ) : two H n ⊆ anyHit H n := by
  rintro V ⟨i,j,_,hi,_⟩
  exact ⟨i,hi⟩

theorem two_other (hv : V ∈ two H n) (k : Fin n) : ∃ i, i ≠ k ∧ V i ∈ H := by
  obtain ⟨i,j,hij,hi,hj⟩ := hv
  by_cases h : i = k
  · subst k
    exact ⟨j,hij.symm,hj⟩
  exact ⟨i,h,hi⟩

theorem two_meas (hh : MeasurableSet H) (n : ℕ) : MeasurableSet (two H n) := by
  simp only [two,setOf_exists]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  by_cases h : i = j
  · simp [h]
  simpa only [h,ne_eq,not_false_eq_true,true_and] using
    (hh.preimage (measurable_pi_apply i)).inter
      (hh.preimage (measurable_pi_apply j))

theorem any_meas (hh : MeasurableSet H) (n : ℕ) : MeasurableSet (anyHit H n) := by
  simp only [anyHit,setOf_exists]
  exact MeasurableSet.iUnion fun i => hh.preimage (measurable_pi_apply i)

theorem two_perm (H : Set Velocity) (V : Configuration n) (e : Equiv.Perm (Fin n)) :
    V ∘ e ∈ two H n ↔ V ∈ two H n := by
  constructor
  · rintro ⟨i,j,h,hi,hj⟩
    exact ⟨e i,e j,e.injective.ne h,hi,hj⟩
  rintro ⟨i,j,h,hi,hj⟩
  exact ⟨e.symm i,e.symm j,e.symm.injective.ne h,by simpa using hi,by simpa using hj⟩

def boost (H : Set Velocity) (V : Configuration n) :=
  1 + (two H n).indicator (fun _ => (1:ℝ)) V

def weight (K : ℝ) (H : Set Velocity) : Configuration n → ℝ :=
  (lowEnergy K n).indicator (boost H)

theorem boost_mem (h : V ∈ two H n) : boost H V = 2 := by
  norm_num [boost,h]

theorem boost_out (h : V ∉ two H n) : boost H V = 1 := by simp [boost,h]

theorem boost_bounds (H : Set Velocity) (V : Configuration n) : boost H V ∈ Icc (1:ℝ) 2 := by
  by_cases h : V ∈ two H n
  · rw [boost_mem h]; norm_num
  rw [boost_out h]; norm_num

theorem weight_meas (hh : MeasurableSet H) (K : ℝ) (n : ℕ) :
    Measurable (weight K H : Configuration n → ℝ) :=
  (measurable_const.add (measurable_const.indicator (two_meas hh n))).indicator
    (lowEnergy_sector K n).measurable

theorem weight_bounds (K : ℝ) (H : Set Velocity) (V : Configuration n) :
    weight K H V ∈ Icc (0:ℝ) 2 := by
  by_cases hv : V ∈ lowEnergy K n
  · rw [weight,indicator_of_mem hv]
    exact ⟨zero_le_one.trans (boost_bounds H V).1,(boost_bounds H V).2⟩
  rw [weight,indicator_of_notMem hv]
  norm_num

theorem weight_perm (K : ℝ) (H : Set Velocity) (V : Configuration n) (e : Equiv.Perm (Fin n)) :
    weight K H (V ∘ e) = weight K H V := by
  have he : FengWangKac.energy (V ∘ e) = FengWangKac.energy V :=
    Equiv.sum_comp e (fun i => bracket (V i)^2)
  have hb : boost H (V ∘ e) = boost H V := by
    by_cases h : V ∈ two H n
    · rw [boost_mem ((two_perm H V e).mpr h),boost_mem h]
    rw [boost_out (mt (two_perm H V e).mp h),boost_out h]
  simp only [weight,indicator,lowEnergy,mem_setOf_eq,he,hb]

end Packets.Static

end FengWangKac.Boltzmann
