import FengWangKac.BoltzmannJump

/-! # Unordered pairs, normalization and counting a marked label -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {g φ : Velocity → ℝ} {L C : ℝ}

open Finset

def pairs (A : Fin n → Fin n → ℝ) := ∑ i, ∑ j, if i < j then A i j else 0

theorem twice_pairs (A : Fin n → Fin n → ℝ) (hs : ∀ i j, A j i = A i j)
    (hz : ∀ i, A i i = 0) : 2 * pairs A = ∑ i, ∑ j, A i j := by
  rw [pairs,two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · rw [if_pos h,if_neg (not_lt.mpr h.le),add_zero]
  · subst j
    simp [hz]
  rw [if_neg (not_lt.mpr h.le),if_pos h,zero_add,hs]

theorem pairs_permute (A : Fin n → Fin n → ℝ) (hs : ∀ i j, A j i = A i j)
    (hz : ∀ i, A i i = 0) (ρ : Equiv.Perm (Fin n)) :
    pairs (fun i j => A (ρ i) (ρ j)) = pairs A := by
  apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  rw [twice_pairs _ (fun i j => hs _ _) (fun i => hz _),twice_pairs A hs hz]
  simp_rw [fun i => Equiv.sum_comp ρ (A (ρ i))]
  exact Equiv.sum_comp ρ fun i => ∑ j, A i j

theorem pair_projection (b : Fin n → ℝ) :
    pairs (fun i j => b i + b j) = ((n:ℝ)-1) * ∑ i, b i := by
  let A := fun i j => if i = j then 0 else b i + b j
  have he : pairs (fun i j => b i + b j) = pairs A := by
    unfold pairs
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [A,h]
  have hs (i j) : A j i = A i j := by simp [A,eq_comm,add_comm]
  have ha (i j) : A i j = b i + b j - (if i = j then 2*b i else 0) := by
    by_cases h : i = j
    · simp [A,h,two_mul]
    simp [A,h]
  rw [he]
  have hh := twice_pairs A hs (fun i => by simp [A])
  simp_rw [ha] at hh
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq,Finset.mem_univ,if_true,← mul_sum] at hh
  linarith only [hh]

theorem pairs_marked (k : Fin n) (a : ℝ) :
    pairs (fun i j => (if i = k then a else 0) + (if j = k then a else 0)) =
      ((n:ℝ)-1)*a := by
  simpa using pair_projection (fun i => if i = k then a else 0)

theorem pairs_agree {A B : Fin n → Fin n → ℝ}
    (he : ∀ i j, i < j → A i j = B i j) : pairs A = pairs B := by
  unfold pairs
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · next h => exact he _ _ h
  rfl

section Integration
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {H : Fin n → Fin n → α → ℝ}

theorem integrable_pairs (h : ∀ i j, i < j → Integrable (H i j) μ) :
    Integrable (fun a => pairs fun i j => H i j a) μ := by
  refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
  by_cases hij : i < j
  · simp only [if_pos hij]
    exact h _ _ hij
  simp only [if_neg hij]
  exact integrable_zero _ _ _

theorem integral_pairs (h : ∀ i j, i < j → Integrable (H i j) μ) :
    (∫ a, pairs (fun i j => H i j a) ∂μ) = pairs fun i j => ∫ a, H i j a ∂μ := by
  have hh (i j) : Integrable (fun a => if i < j then H i j a else 0) μ := by
    by_cases hij : i < j
    · simpa only [if_pos hij] using h i j hij
    simp [hij]
  unfold pairs
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hh i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => hh i j)]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i < j <;> simp [hij]

end Integration
end FengWangKac.Boltzmann
