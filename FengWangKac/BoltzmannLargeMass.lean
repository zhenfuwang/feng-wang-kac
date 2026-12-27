import FengWangKac.BoltzmannTruncatedWeight

/-! # Second moment of the total weight of the large coordinates -/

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

def largeMass (g : α → ℝ) (T : ℝ) (x : Fin n → α) := ∑ i, highWeight g T (x i)

omit [IsProbabilityMeasure μ] in
theorem PowerWeight.large_meas (h : PowerWeight μ g p A) (T : ℝ) :
    Measurable (largeMass (n := n) g T) := by
  have hm := h.high_meas T
  unfold largeMass
  fun_prop

omit [IsProbabilityMeasure μ] in
theorem PowerWeight.large_nonneg (h : PowerWeight μ g p A) (T : ℝ) (x : Fin n → α) :
    0 ≤ largeMass g T x := sum_nonneg fun _ _ => (h.high_bound T _).1

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Joint.large_pair (hj : Joint ν g p A) (h : PowerWeight μ g p A)
    (hT : 0 < T) (i j : Fin n) :
    Expected ν (fun x => highWeight g T (x i) * highWeight g T (x j))
      ((if i = j then A else 0) + ((T^(p-1))⁻¹*A)^2) := by
  have hm : Measurable (fun x : Fin n → α => highWeight g T (x i)*highWeight g T (x j)) :=
    ((h.high_meas T).comp (measurable_pi_apply i)).mul
    ((h.high_meas T).comp (measurable_pi_apply j))
  have hp (x : Fin n → α) := mul_nonneg (h.high_bound T (x i)).1 (h.high_bound T (x j)).1
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    refine ((hj.square h i).mono hm hp (fun x => ?_)).trans
      (le_add_of_nonneg_right (sq_nonneg _))
    rw [← sq]
    exact pow_le_pow_left₀ (h.high_bound T _).1 (h.high_bound T _).2 _
  rw [if_neg hij,zero_add,mul_pow]
  refine ((hj.pair hij).scale (sq_nonneg (T^(p-1))⁻¹)).mono hm hp fun x => ?_
  have he := mul_le_mul (h.high_power hT (x i)) (h.high_power hT (x j))
    (h.high_bound T (x j)).1 ((h.high_bound T (x i)).1.trans (h.high_power hT _))
  exact he.trans_eq (by ring)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Joint.large_square (hj : Joint ν g p A) (h : PowerWeight μ g p A)
    (hT : 0 < T) :
    Expected ν (fun x => largeMass g T x ^ 2)
      (n*A + (n:ℝ)^2*((T^(p-1))⁻¹*A)^2) := by
  let u := fun (i j : Fin n) (x : Fin n → α) => highWeight g T (x i)*highWeight g T (x j)
  let b := fun (i j : Fin n) => (if i = j then A else 0) + ((T^(p-1))⁻¹*A)^2
  have he (i) (_ : i ∈ univ) := Expected.sum (u := u i) (b := b i) univ
    (fun j _ => hj.large_pair h hT i j)
  have hh := Expected.sum (u := fun i x => ∑ j, u i j x) (b := fun i => ∑ j, b i j) univ he
  have hb : (∑ i, ∑ j, b i j) = n*A + (n:ℝ)^2*((T^(p-1))⁻¹*A)^2 := by
    simp [b,sum_add_distrib]
    ring
  rw [hb] at hh
  simpa only [largeMass,sq,← mul_sum,← sum_mul,u] using hh

end FengWangKac.Boltzmann.Sums
