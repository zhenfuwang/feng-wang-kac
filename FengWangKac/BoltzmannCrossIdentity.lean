import FengWangKac.BoltzmannCrossLinear

/-! # Exact separation of the mixed contribution across a cut -/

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

namespace MultKernel

omit [IsProbabilityMeasure μ] in
theorem cross_identity (h : MultKernel μ g p A H) (T : ℝ) (I : Finset (Fin n)) (x : Fin n → α) :
    splitSum (crossPair H g T) I x =
    (1+massOn g T I x) * (∑ j ∈ Iᶜ, crossLinear μ H g T I x (x j)) +
      ((Iᶜ).card:ℝ) * ∑ i ∈ I, crossMean μ H g T (x i) := by
  have hp := (h.mass_range T I x).1
  have he : 1+massOn g T I x ≠ 0 := by positivity
  rw [splitSum,sum_comm,mul_sum]
  simp only [crossLinear,mul_div_cancel₀ _ he,crossResidual,sum_sub_distrib,
    sum_const,nsmul_eq_mul,sub_add_cancel]

omit [IsProbabilityMeasure μ] in
theorem cross_error (h : MultKernel μ g p A H) (hT : 0 < T) (I : Finset (Fin n)) (x : Fin n → α) :
    |((Iᶜ).card:ℝ) * ∑ i ∈ I, crossMean μ H g T (x i)| ≤ n * (tailMean T p A * massOn g T I x) := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hc : ((Iᶜ).card:ℝ) ≤ n := by
    exact_mod_cast (show (Iᶜ).card ≤ n by simpa using card_le_univ Iᶜ)
  refine mul_le_mul hc ?_ (abs_nonneg _) (Nat.cast_nonneg _)
  simp only [massOn,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h.cross_mean_bound hT (x i))

omit [IsProbabilityMeasure μ] in
theorem cross_coarse (h : MultKernel μ g p A H) (hT : 0 < T)
    (I : Finset (Fin n)) (x : Fin n → α) :
    |splitSum (crossPair H g T) I x| ≤ n * (T * massOn g T I x) := by
  have hc : ((Iᶜ).card:ℝ) ≤ n := by
    exact_mod_cast (show (Iᶜ).card ≤ n by simpa using card_le_univ Iᶜ)
  have hv : (∑ j ∈ Iᶜ, lowWeight g T (x j)) ≤ n*T := by
    have hh (j : Fin n) (_ : j ∈ Iᶜ) : lowWeight g T (x j) ≤ T := by
      unfold lowWeight; split <;> linarith
    exact (sum_le_sum hh).trans (by rw [sum_const,nsmul_eq_mul]; gcongr)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => h.cross_bound T (x i) (x j))))).trans ?_)
  simp only [← mul_sum,← sum_mul]
  exact (mul_le_mul_of_nonneg_left hv (h.mass_range T I x).1).trans_eq (by ring)

end MultKernel

end FengWangKac.Boltzmann.Sums
