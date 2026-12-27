import FengWangKac.BoltzmannAllCuts
import FengWangKac.BoltzmannSmallCost

/-! # Combining the two squares with the mixed rectangle -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}
variable {ν : Measure (Fin n → α)} [IsProbabilityMeasure ν]
variable {U V W : (Fin n → α) → ℝ} {I : Finset (Fin n)}
variable {T R L K : ℝ}
open InformationTheory

def productCost (p A D : ℝ) :=
  smallCost p A D + 2*(A+A^2) + 8*splitCost p A D

namespace MultKernel

omit [IsProbabilityMeasure μ] in
theorem split_pair (h : MultKernel μ g p A H) (T : ℝ) (x y : α) :
    H (x,y) = smallPair H g T (x,y) + largePair H g T (x,y) +
      (crossPair H g T (x,y) + crossPair H g T (y,x)) := by
  by_cases hx : g x ≤ T <;> by_cases hy : g y ≤ T <;>
    simp [smallPair,largePair,crossPair,retained,hx,hy,h.center.symmetry x y]

omit [IsProbabilityMeasure μ] in
theorem split_stat (h : MultKernel μ g p A H) (T : ℝ) (x : Fin n → α) :
    stat n H x = stat n (smallPair H g T) x + stat n (largePair H g T) x +
      ((n:ℝ)-1)⁻¹ * offDiagonal (crossPair H g T) x := by
  have he := funext (fun i => funext (fun j => h.split_pair T (x i) (x j)))
  unfold stat pairSum
  rw [he,pairs_add,pairs_add,directed_pairs,mul_add,mul_add]

theorem estimate (h : MultKernel μ g p A H) (hn : 2 ≤ n)
    (hk : klDiv ν (law μ n) ≠ ∞) (hj : Joint ν g p A) :
    Expected ν (fun x => |stat n H x|) (productCost p A (klDiv ν (law μ n)).toReal) := by
  let T := powerLevel n p
  have hb := (hj.mass_cost h.toPowerWeight (by omega : 0 < n)).scale zero_le_two
  have hu := ((h.small_cost hn hk hj).add hb).add (h.directed_cost hn hk hj)
  refine hu.mono (stat_abs_meas h.center.measurable n n) (fun _ => abs_nonneg _) ?_
  intro x
  rw [h.split_stat T x]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add le_rfl (h.large_stat hn T x))) le_rfl)

end MultKernel

end FengWangKac.Boltzmann.Sums
