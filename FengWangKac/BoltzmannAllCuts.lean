import FengWangKac.BoltzmannCrossCost

/-! # Reassembling ordered mixed pairs from all cuts -/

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

theorem avg_abs (u : Mask n → ℝ) : |avg u| ≤ avg (fun x => |u x|) := by
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
  rw [abs_mul,abs_of_pos (cutWeight_pos n)]

omit [MeasurableSpace α] in
theorem directed_pairs (H : α × α → ℝ) (x : Fin n → α) :
    pairs (fun i j => H (x i,x j) + H (x j,x i)) = offDiagonal H x := by
  have he : (fun i j => H (x i,x j) + H (x j,x i)) =
      fun i j => H (x j,x i) + H (x i,x j) := by funext i j; exact add_comm _ _
  rw [he]
  rw [oriented_sum (fun i j => H (x j,x i)),offDiagonal]
  refine sum_congr rfl fun i _ => ?_
  exact sub_eq_iff_eq_add.mpr (sum_erase_add _ (fun j => H (x i,x j)) (mem_univ i)).symm

omit [MeasurableSpace α] in
theorem directed_bound (hn : 2 ≤ n) (H : α × α → ℝ) (x : Fin n → α) :
    |((n:ℝ)-1)⁻¹ * offDiagonal H x| ≤
      8 * avg (fun I => (n:ℝ)⁻¹ * |splitSum H I x|) := by
  have he : offDiagonal H x = 4 * avg (fun I => splitSum H I x) := by
    rw [← cut_identity,show cuts n = univ by ext; simp [cuts],← avg_mul]
    rfl
  rw [he,abs_mul,abs_mul,abs_of_nonneg (normalization_le hn).1,
    abs_of_pos (by norm_num : (0:ℝ) < 4),avg_mul]
  refine (mul_le_mul (normalization_le hn).2 (mul_le_mul_of_nonneg_left
    (avg_abs (fun I => splitSum H I x)) (by norm_num : (0:ℝ) ≤ 4))
    (by positivity) (by positivity)).trans_eq ?_
  ring

theorem MultKernel.directed_cost (h : MultKernel μ g p A H) (hn : 2 ≤ n)
    (hk : klDiv ν (law μ n) ≠ ∞) (hj : Joint ν g p A) :
    Expected ν (fun x => |((n:ℝ)-1)⁻¹ * offDiagonal (crossPair H g (powerLevel n p)) x|)
      (8 * splitCost p A (klDiv ν (law μ n)).toReal) := by
  let L := crossPair H g (powerLevel n p)
  have hm : Measurable (fun x : Fin n → α => |((n:ℝ)-1)⁻¹ * offDiagonal L x|) := by
    have : Measurable L := h.cross_meas _
    unfold offDiagonal
    fun_prop
  have hu := Expected.average (u := fun I x => (n:ℝ)⁻¹ * |splitSum L I x|)
    (fun I => h.split_cost (by omega) hk hj I)
  exact (hu.scale (by norm_num : (0:ℝ) ≤ 8)).mono hm (fun _ => abs_nonneg _)
    (directed_bound hn L)

end FengWangKac.Boltzmann.Sums
