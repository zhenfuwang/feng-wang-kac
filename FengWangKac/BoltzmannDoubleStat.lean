import FengWangKac.BoltzmannExchangePairs

/-! # The exact comparison between a pair sum and its symmetrization -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

omit [IsProbabilityMeasure μ] in
theorem Centered.doubleStat_meas (hc : Centered μ H) :
    Measurable (doubleStat (n := n) N H) := by
  have hm := hc.measurable
  unfold doubleStat
  simp_rw [← sum_edges]
  unfold delta
  fun_prop

theorem pairs_add (u v : Fin n → Fin n → ℝ) :
    pairs (fun i j => u i j + v i j) = pairs u + pairs v := by
  simp only [← sum_edges,sum_add_distrib]

theorem pairs_sub (u v : Fin n → Fin n → ℝ) :
    pairs (fun i j => u i j - v i j) = pairs u - pairs v := by
  simp only [← sum_edges,sum_sub_distrib]

omit [IsProbabilityMeasure μ] in
theorem Centered.doubleStat_eq (hc : Centered μ H) (N : ℕ) (X Y : Fin n → α) :
    doubleStat N H (X,Y) = stat N H X + ((N:ℝ)-1)⁻¹ * (pairSum H Y - mixed H X Y) := by
  have he : delta H (X,Y) = fun i j =>
      H (X i,X j) + H (Y i,Y j) - (H (X i,Y j) + H (X j,Y i)) := by
    funext i j
    unfold delta
    dsimp
    rw [hc.symmetry (Y i) (X j)]
    ring
  rw [doubleStat,he,pairs_sub,pairs_add,oriented_sum (fun i j => H (X i,Y j))]
  unfold stat pairSum mixed mixedRow rowSum
  ring

end FengWangKac.Boltzmann.Sums
