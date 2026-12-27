import FengWangKac.BoltzmannSignMatrix

/-! # Cutting a quadratic form and resampling one side of a cut -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
open scoped symmDiff

def translate (y : Mask n) : Equiv.Perm (Mask n) where
  toFun x := x ∆ y
  invFun x := x ∆ y
  left_inv _ := symmDiff_symmDiff_cancel_right _ _
  right_inv _ := symmDiff_symmDiff_cancel_right _ _

theorem resample (I : Mask n) (F : Mask n → Mask n → ℝ)
    (h : ∀ x y, F (x ∆ (y \ I)) (x ∆ (y \ I)) = F x (x ∆ y)) :
    avg (fun x => F x x) = avg (fun x => avg (F x)) := by
  have he (y : Mask n) : avg (fun x => F x (x ∆ y)) = avg (fun x => F x x) := by
    simp_rw [← h]
    exact avg_perm (fun x => F x x) (translate (y \ I))
  have hh (x : Mask n) : avg (fun y => F x (x ∆ y)) = avg (F x) := by
    simp_rw [symmDiff_comm x]
    exact avg_perm (F x) (translate x)
  rw [← avg_const n (avg (fun x => F x x))]
  refine Eq.trans (congrArg avg (funext fun y => (he y).symm)) ?_
  rw [avg_comm]
  exact congrArg avg (funext hh)

def cut (H : Fin n → Fin n → ℝ) (I : Mask n) (i j : Fin n) :=
  if i ∈ I ∧ j ∉ I then H i j else 0

theorem cut_le (H : Fin n → Fin n → ℝ) (I : Mask n) :
    squareSum (cut H I) ≤ squareSum H := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  unfold cut
  split <;> simp [sq_nonneg]

theorem bilinear_cut (H : Fin n → Fin n → ℝ) (I x y : Mask n) :
    bilinear (cut H I) x y = ∑ i ∈ I, ∑ j ∈ Iᶜ, H i j * sign i x * sign j y := by
  unfold bilinear
  rw [← sum_subset (subset_univ I) (by
    intro i _ hi
    simp [cut,hi])]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_subset (subset_univ Iᶜ) (by
    intro j _ hj
    simp [cut,not_not.mp (mt mem_compl.mpr hj)])]
  exact sum_congr rfl fun j hj => by rw [cut,if_pos ⟨hi,mem_compl.mp hj⟩]

theorem cut_resample (H : Fin n → Fin n → ℝ) (I : Mask n) (f : ℝ → ℝ) :
    avg (fun x => f (bilinear (cut H I) x x)) =
      avg (fun x => avg (fun y => f (bilinear (cut H I) x y))) := by
  refine resample I (fun x y => f (bilinear (cut H I) x y)) ?_
  intro x y
  apply congrArg f
  rw [bilinear_cut,bilinear_cut]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp [sign,mem_symmDiff,hi,mem_compl.mp hj]

end FengWangKac.Boltzmann.Sums
