import FengWangKac.SharpPairTailOrdered

/-!
# Averaging the exceptional pair test
-/

noncomputable section
open MeasureTheory Real Finset
open scoped Classical
namespace FengWangKac.Sharp.Pair
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m q : ℕ} {a : α → ℝ} {b : α × α → ℝ} {r : (Fin m → α) → ℝ} {u A : ℝ}

theorem sum_square_cost (ht : LabelTests μ r a b) (hl : Likelihood (law μ m) r u A)
    (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x) :
    Integrable (fun X => r X * ∑ j, tailSquare a (X j)) (law μ m) ∧
    (∫ X, r X * ∑ j, tailSquare a (X j) ∂law μ m) ≤ 4 * (m * μ.real (bad a)) := by
  have he : (fun X => r X * ∑ j, tailSquare a (X j)) =
      (fun X => ∑ j, r X * tailSquare a (X j)) := funext fun _ => mul_sum ..
  have hi (i : Fin m) (_ : i ∈ univ) := (one_cost ht hl ha ha₀ i).1
  rw [he]
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  refine (sum_le_sum (s := univ) (fun i _ => (one_cost ht hl ha ha₀ i).2)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]

theorem pair_cost (ht : LabelTests μ r a b) (hl : Likelihood (law μ m) r u A)
    (hm : 2 ≤ m) (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ z, 0 ≤ b z) :
    Integrable (fun z => b z * tailPair a z) (μ.prod μ) ∧
    (m:ℝ)^2 * (∫ z, b z * tailPair a z ∂μ.prod μ) ≤
      (∫ X, r X * countTest (bad a) X ^ 3 ∂law μ m) + 4 * (m * μ.real (bad a)) := by
  have hi := (two_cost ht hl ha ha₀ hb₀ ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)).1
  obtain ⟨hj,he⟩ := ordered_cost ht hl hm ha ha₀ hb₀
  obtain ⟨hk,hu⟩ := sum_square_cost ht hl ha ha₀
  have hh := (count_test (m := m) (bad_measurable ha)).pow 3
  obtain ⟨C,hC⟩ := hh.bound
  have hc : Integrable (fun X => r X * countTest (bad a) X ^ 3) (law μ m) := by
    simp_rw [mul_comm (r _)]
    exact hl.integrable.bdd_mul hh.meas.aestronglyMeasurable
      ⟨C,fun x => by rw [Real.norm_eq_abs]; exact hC x⟩
  have hb := integral_mono_ae (hj.const_mul (2:ℝ)) (hc.add hk) (by
    filter_upwards [hl.nonneg] with X hx
    simp only [Pi.add_apply]
    rw [mul_left_comm (2:ℝ),← mul_add]
    exact mul_le_mul_of_nonneg_left (pairSum_le a X) hx)
  rw [integral_const_mul,he,integral_add' hc hk] at hb
  have h₀ : (m:ℝ)^2 ≤ 2*((m:ℝ)*(m-1:ℝ)) := by
    have hn : 2 ≤ (m:ℝ) := by exact_mod_cast hm
    nlinarith
  refine ⟨hi,?_⟩
  have hv : 0 ≤ (∫ z, b z * tailPair a z ∂μ.prod μ) :=
    integral_nonneg fun _ => mul_nonneg (hb₀ _) (tailPair_nonneg _ _)
  linarith only [mul_le_mul_of_nonneg_right h₀ hv,hb,hu]

end FengWangKac.Sharp.Pair
