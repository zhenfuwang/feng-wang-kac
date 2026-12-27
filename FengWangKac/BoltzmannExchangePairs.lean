import FengWangKac.BoltzmannMixedVariance

/-! # Double differences and coordinate swaps of unordered pair sums -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def delta (H : α × α → ℝ) (z : Copies n α) (i j : Fin n) :=
  H (z.1 i,z.1 j) - H (z.1 i,z.2 j) - H (z.2 i,z.1 j) + H (z.2 i,z.2 j)

def doubleStat (N : ℕ) (H : α × α → ℝ) (z : Copies n α) :=
  ((N:ℝ)-1)⁻¹ * pairs (delta H z)

def matrix (N : ℕ) (H : α × α → ℝ) (z : Copies n α) (i j : Fin n) :=
  if i < j then ((N:ℝ)-1)⁻¹ * delta H z i j else 0

theorem delta_swap (H : α × α → ℝ) (z : Copies n α) (x : Mask n) (i j : Fin n) :
    delta H (Sharp.Ghost.exchange x z) i j = delta H z i j * sign i x * sign j x := by
  by_cases hi : i ∈ x <;> by_cases hj : j ∈ x <;>
    simp [delta,Sharp.Ghost.exchange,mix,sign,hi,hj] <;> ring

theorem stat_swap (N : ℕ) (H : α × α → ℝ) (z : Copies n α) (x : Mask n) :
    doubleStat N H (Sharp.Ghost.exchange x z) = bilinear (matrix N H z) x x := by
  simp only [doubleStat,pairs,bilinear,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [matrix,h,delta_swap,mul_assoc]

theorem oriented_sum (v : Fin n → Fin n → ℝ) :
    pairs (fun i j => v i j + v j i) = ∑ j, ((∑ i, v i j) - v j j) := by
  simp only [pairs,ite_add_zero, sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  conv_rhs =>
    enter [2,j]
    rw [← sum_ite_eq' univ j (fun i => v i j) |>.trans (if_pos (mem_univ j)),← sum_sub_distrib]
  rw [sum_comm (s := univ) (t := univ) (f := fun j i => v i j - if i = j then v i j else 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · subst j; simp
  simp [h,h.ne',not_lt.mpr h.le]

end FengWangKac.Boltzmann.Sums
