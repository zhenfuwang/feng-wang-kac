import FengWangKac.BoltzmannRateLinear
import FengWangKac.BoltzmannFrequency

/-! # Reversible rate restrictions by pair energy -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann


variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal
variable {R T t : ℝ} {u : ℝ → Velocity → ℝ} {S : Set (Configuration n)}
variable {d M : ℝ} {b : Angular}
variable {K : ℝ} {G : Configuration n → ℝ}
open scoped Topology
variable {γ D : ℝ} {p : Pair} {σ : Direction} {W' : Rate}

theorem continuous_energy : Continuous energy := by unfold energy; fun_prop

theorem energy_nonneg (p : Pair) : 0 ≤ energy p := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem speed_sq (p : Pair) : speed p ^ 2 ≤ 2 * energy p := by
  rw [energy_eq]
  nlinarith [sq_nonneg ‖center p‖]

namespace Rate

def slice (W : Rate) {U : Set ℝ} (h : MeasurableSet U) : Rate where
  value z := U.indicator (fun _ => W z) (energy (before z))
  measurable := by
    have hs : MeasurableSet {z : Event | energy (before z) ∈ U} :=
      (continuous_energy.measurable.comp measurable_fst) h
    exact W.measurable.indicator hs
  nonneg z := by
    by_cases hz : energy (before z) ∈ U
    · rw [indicator_of_mem hz]
      exact W.nonneg z
    rw [indicator_of_notMem hz]
  reverse_eq z := by
    rw [before_reverse,W.reverse_eq,after,energy_outgoing]
    rfl
  exchange_eq z := by
    rw [before_exchange,W.exchange_eq,show energy (before z).swap = energy (before z) from
      add_comm _ _]

open Classical in
theorem slice_eq (W : Rate) {U : Set ℝ} (h : MeasurableSet U) (z : Event) :
    W.slice h z = if energy (before z) ∈ U then W z else 0 := by
  classical
  simp only [slice,Set.indicator]

theorem slice_le (W : Rate) {U : Set ℝ} (h : MeasurableSet U) (z : Event) :
    W.slice h z ≤ W z := by
  classical
  rw [slice_eq]
  split
  · exact le_rfl
  exact W.nonneg _

def below (W : Rate) (K : ℝ) := W.slice (measurableSet_Iic (a := K))
def above (W : Rate) (K : ℝ) := W.slice (measurableSet_Ioi (a := K))

theorem below_eq (W : Rate) (K : ℝ) (z : Event) :
    W.below K z = if energy (before z) ≤ K then W z else 0 := by
  by_cases h : energy (before z) ≤ K <;> simp [below,slice,Set.indicator,h]

theorem above_eq (W : Rate) (K : ℝ) (z : Event) :
    W.above K z = if K < energy (before z) then W z else 0 := by
  by_cases h : K < energy (before z) <;> simp [above,slice,Set.indicator,h]

theorem partition (W : Rate) (K : ℝ) : Combination W (W.below K) (W.above K) 1 1 := by
  intro z
  rcases le_or_gt (energy (before z)) K with h|h
  · simp [below_eq,above_eq,h,not_lt.mpr h]
  simp [below_eq,above_eq,h,not_le.mpr h]

theorem below_mono (W : Rate) (h : K ≤ D) (z : Event) : W.below K z ≤ W.below D z := by
  rw [below_eq,below_eq]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact False.elim (h₂ (h₁.trans h))
  · exact W.nonneg z
  exact le_rfl

theorem bounded_of_le (hw : W.pair.Bounded L) (h : ∀ z, W' z ≤ W z) :
    W'.pair.Bounded L := by
  have hi (p : Pair) : Integrable (fun σ => W' (p,σ)) surface := by
    refine (hw.integrable p).mono' (W'.measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards with σ
    rw [Real.norm_of_nonneg (W'.nonneg _)]
    exact h _
  exact ⟨hw.nonneg,hi,fun p => (integral_mono (hi p) (hw.integrable p)
    (fun σ => h (p,σ))).trans (hw.bound p)⟩

end Rate
end FengWangKac.Boltzmann
