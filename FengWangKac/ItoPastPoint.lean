import FengWangKac.ItoIntegrates

/-! # Strict left endpoints on the refining time grids -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
open KacProcess.Grid
variable {n k : ℕ}

def previous (n : ℕ) (t : ℝ) : ℕ := ⌈t / width n⌉₊ - 1

theorem previous_cell (n : ℕ) (ht : 0 < t) :
    t ∈ Ioc (point n (previous n t)) (point n (previous n t+1)) := by
  have hp : 0 < ⌈t / width n⌉₊ := Nat.ceil_pos.mpr (div_pos ht (width_pos n))
  have he : previous n t + 1 = ⌈t / width n⌉₊ := Nat.sub_add_cancel hp
  constructor
  · apply (lt_div_iff₀ (width_pos n)).mp
    exact Nat.lt_ceil.mp (by omega)
  rw [he]
  exact (div_le_iff₀ (width_pos n)).mp (Nat.le_ceil _)

theorem previous_eq (ht : t ∈ Ioc (point n k) (point n (k+1))) :
    previous n t = k := by
  have h := previous_cell n ((point_nonneg n k).trans_lt ht.1)
  apply le_antisymm
  · by_contra! he
    exact (not_lt.mpr (ht.2.trans ((point_mono n).monotone he))) h.1
  by_contra! he
  exact (not_lt.mpr (h.2.trans ((point_mono n).monotone he))) ht.1

theorem previous_tendsto (ht : 0 < t) :
    Tendsto (fun n => point n (previous n t)) atTop (𝓝 t) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n => t - width n) atTop (𝓝 t) by simpa using tendsto_const_nhds.sub width_zero)
    tendsto_const_nhds _ (fun n => (previous_cell n ht).1.le)
  intro n
  rw [sub_le_iff_le_add,← point_succ]
  exact (previous_cell n ht).2

end FengWangKac.Ito
