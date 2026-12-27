import FengWangKac.BoltzmannSignQuadratic

/-! # Localizing the independent-copy argument to a measurable set of configurations -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}
abbrev Copies (n : ℕ) (α : Type*) := (Fin n → α) × (Fin n → α)
open scoped symmDiff
variable {F : Copies n α → ℝ}

omit [MeasurableSpace α] in
@[simp] theorem exchange_empty (z : Copies n α) : exchange ∅ z = z := by
  ext i <;> simp [exchange,mix]

omit [MeasurableSpace α] in
theorem exchange_comp (x y : Mask n) (z : Copies n α) :
    exchange x (exchange y z) = exchange (x ∆ y) z := by
  apply Prod.ext <;> funext i <;> by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;>
    simp [exchange,mix,mem_symmDiff,hx,hy]

omit [MeasurableSpace α] in
theorem avg_exchange (F : Copies n α → ℝ) (y : Mask n) (z : Copies n α) :
    avg (fun x => F (exchange x (exchange y z))) = avg (fun x => F (exchange x z)) := by
  simp_rw [exchange_comp]
  exact avg_perm (fun x => F (exchange x z)) (translate y)

omit [MeasurableSpace α] in
theorem exchange_cap {S : Set (Copies n α)} (hF : ∀ z, 0 ≤ F z) (hC : 0 ≤ C)
    (hb : ∀ z ∈ S, avg (fun x => F (exchange x z)) ≤ C) (z : Copies n α) :
    avg (fun x => S.indicator F (exchange x z)) ≤ C := by
  by_cases h : ∃ y, exchange y z ∈ S
  · obtain ⟨y,hy⟩ := h
    refine (avg_mono (g := fun x => F (exchange x z))
      (fun _ => Set.indicator_le_self' (fun x _ => hF x) _)).trans ?_
    rw [← avg_exchange F y z]
    exact hb _ hy
  exact avg_le fun x => (Set.indicator_of_notMem (not_exists.mp h x) F).le.trans hC

theorem exchange_integrable {S : Set (Copies n α)} (hs : MeasurableSet S)
    (hm : Measurable F) (hF : ∀ z, 0 ≤ F z) (hC : 0 ≤ C)
    (hb : ∀ z ∈ S, avg (fun x => F (exchange x z)) ≤ C) :
    Integrable (S.indicator F) (doubleLaw μ n) := by
  refine (integrable_const (C / cutWeight n)).mono' (hm.indicator hs).aestronglyMeasurable ?_
  filter_upwards with z
  have hp (z : Copies n α) : 0 ≤ S.indicator F z := Set.indicator_nonneg (fun x _ => hF x) _
  rw [Real.norm_of_nonneg (hp z),le_div_iff₀ (cutWeight_pos n),mul_comm]
  have hi := single_le_sum (s := univ) (f := fun x => cutWeight n * S.indicator F (exchange x z))
    (fun x _ => mul_nonneg (cutWeight_pos n).le (hp _)) (mem_univ ∅)
  simp only [exchange_empty] at hi
  exact hi.trans (exchange_cap hF hC hb z)

theorem exchange_estimate {S : Set (Copies n α)} (hs : MeasurableSet S)
    (hm : Measurable F) (hF : ∀ z, 0 ≤ F z) (hC : 0 ≤ C)
    (hb : ∀ z ∈ S, avg (fun x => F (exchange x z)) ≤ C) :
    Integrable (S.indicator F) (doubleLaw μ n) ∧
      (∫ z, S.indicator F z ∂doubleLaw μ n) ≤ C := by
  have hi := exchange_integrable (μ := μ) hs hm hF hC hb
  refine ⟨hi,le_trans (signed_comparison hi (integrable_const C) ?_) (by simp)⟩
  filter_upwards with z
  have hh := (exchange_cap hF hC hb z).trans_eq (avg_const n C).symm
  simp only [avg,← mul_sum] at hh
  exact le_of_mul_le_mul_left hh (cutWeight_pos n)

end FengWangKac.Boltzmann.Sums
