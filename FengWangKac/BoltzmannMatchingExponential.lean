import FengWangKac.BoltzmannMatchingNumber
import FengWangKac.BoltzmannExpected

/-! # Exponential moments for the matching number without independence of adjacent edges -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {P Q : α × α → ℝ} {E E' : Set (α × α)} {X Y : Fin n → α}

open Finset Sums Sharp.Rosenthal

theorem partition_bound (I : Finset (Fin n)) (hi : Integrable P (μ.prod μ))
    (hp : ∀ z, 0 ≤ P z) :
    Expected (law μ n) (fun X => partition I (edgeWeights P X))
      (exp ((n:ℝ)*(n-1)/2 * ∫ z, P z ∂μ.prod μ)) := by
  obtain ⟨hj,he⟩ := partition_product I hi
  exact ⟨hj,he.trans_le (uniform_upper I (integral_nonneg hp))⟩

omit [MeasurableSpace α] in
theorem exp_number_le (I : Finset (Fin n)) (hs : 0 ≤ s) (E : Set (α × α)) (X : Fin n → α) :
    exp (s * number I E X) ≤
      partition I (edgeWeights (E.indicator (fun _ => exp s - 1)) X) := by
  obtain ⟨M,hM,hr,he⟩ := maximum I E X
  have hp : 0 ≤ exp s - 1 := sub_nonneg.mpr (one_le_exp hs)
  refine le_trans ?_ (lower hM (w := edgeWeights (E.indicator (fun _ => exp s - 1)) X)
    (fun _ => Set.indicator_nonneg (fun _ _ => hp) _))
  have hu (e) (hm : e ∈ M) :
      1 + edgeWeights (E.indicator (fun _ => exp s - 1)) X e = exp s := by
    rw [edgeWeights,indicator_of_mem (hr e hm),add_sub_cancel]
  rw [he,prod_congr rfl hu,prod_const,mul_comm,Real.exp_nat_mul]

theorem exponential (I : Finset (Fin n)) (hs : 0 ≤ s) (hE : MeasurableSet E) :
    Expected (law μ n) (fun X => exp (s * number I E X))
      (exp ((n:ℝ)*(n-1)/2 * ((μ.prod μ).real E * (exp s-1)))) := by
  have hi : Integrable (E.indicator (fun _ => exp s - 1)) (μ.prod μ) :=
    (integrable_const _).indicator hE
  have hp := sub_nonneg.mpr (one_le_exp hs)
  have ht := partition_bound I hi (fun _ => Set.indicator_nonneg (fun _ _ => hp) _)
  rw [integral_indicator hE,setIntegral_const,smul_eq_mul] at ht
  have hm : Measurable (fun X => (number I E X : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (measurable_number I hE)
  exact ht.mono (measurable_const.mul hm).exp
    (fun _ => (exp_pos _).le) (exp_number_le I hs E)

end Matching

end FengWangKac.Boltzmann
