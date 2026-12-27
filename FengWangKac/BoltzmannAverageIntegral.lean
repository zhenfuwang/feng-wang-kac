import FengWangKac.BoltzmannExchangeAverage

/-! # Integrating a sign average bounded by a random majorant -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

omit [IsProbabilityMeasure μ] in
theorem integral_avg {F : Mask n → α → ℝ} (hi : ∀ x, Integrable (F x) μ) :
    Integrable (fun z => avg (fun x => F x z)) μ ∧
    (∫ z, avg (fun x => F x z) ∂μ) = avg (fun x => ∫ z, F x z ∂μ) := by
  have h (x) (_ : x ∈ univ) := (hi x).const_mul (cutWeight n)
  unfold avg
  refine ⟨integrable_finset_sum _ h,?_⟩
  rw [integral_finset_sum _ h]
  exact sum_congr rfl fun x _ => integral_const_mul _ _

theorem exchange_majorant {F U : Copies n α → ℝ}
    (hm : Measurable F) (hF : ∀ z, 0 ≤ F z) (hU : Integrable U (doubleLaw μ n))
    (hb : ∀ z, avg (fun x => F (Sharp.Ghost.exchange x z)) ≤ U z) :
    Integrable F (doubleLaw μ n) ∧
    (∫ z, F z ∂doubleLaw μ n) ≤ ∫ z, U z ∂doubleLaw μ n := by
  have hi : Integrable F (doubleLaw μ n) := by
    refine (hU.div_const (cutWeight n)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (hF z),le_div_iff₀ (cutWeight_pos n),mul_comm]
    have hh := single_le_sum (s := univ)
      (f := fun x => cutWeight n * F (Sharp.Ghost.exchange x z))
      (fun x _ => mul_nonneg (cutWeight_pos n).le (hF _)) (mem_univ ∅)
    simp only [exchange_empty] at hh
    exact hh.trans (hb z)
  have hx (x : Mask n) : Integrable (fun z => F (Sharp.Ghost.exchange x z)) (doubleLaw μ n) :=
    (exchange_law x).integrable_comp_of_integrable hi
  obtain ⟨hu,he⟩ := integral_avg (F := fun x z => F (Sharp.Ghost.exchange x z)) hx
  simp_rw [fun x => exchange_integral x hi,avg_const] at he
  exact ⟨hi,he.symm.le.trans (integral_mono hu hU hb)⟩

end FengWangKac.Boltzmann.Sums
