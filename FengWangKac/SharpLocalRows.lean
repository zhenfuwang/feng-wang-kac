import FengWangKac.SharpLocalRowPoint

/-!
# Conditional entropy summed over labels

For each fixed label the ordered pair sum costs the positive part of
the joint entropy on that label's event plus its reference probability.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped Classical
namespace FengWangKac.Sharp
open Rosenthal Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m q : ℕ} {r : (Fin m → α) → ℝ} {a : α → ℝ} {b : α × α → ℝ} {U : Set α} {u A : ℝ}

theorem log_indicator (hl : Likelihood (law μ m) r u A) (hu : 1 < u)
    (hU : MeasurableSet U) (i : Fin m) :
    Integrable (fun X => logCost (r X) * U.indicator (fun _ => (1:ℝ)) (X i)) (law μ m) := by
  have hi := (hl.log_integrable hu).indicator (hU.preimage (measurable_pi_apply i))
  refine hi.congr (ae_of_all _ fun X => ?_)
  by_cases hx : X i ∈ U <;> simp [Set.indicator,hx]

theorem TwoLabels.row_cost (h : TwoLabels μ r a b) (hl : Likelihood (law μ m) r u A)
    (hu : 1 < u) (hU : MeasurableSet U) (i : Fin m) :
    ((m:ℝ) - 1) * (∫ z in U ×ˢ Set.univ, row a b z ∂μ.prod μ) ≤
      (∫ X, logCost (r X) * U.indicator (fun _ => (1:ℝ)) (X i) ∂law μ m) + μ.real U := by
  let g (j : Fin m) (X : Fin m → α) := r X * rowTest a b U (X i,X j)
  have hg (j) (hj : j ∈ univ.erase i) : Integrable (g j) (law μ m) :=
    (h.row_observable hl.integrable hl.nonneg hU i j (mem_erase.mp hj).1.symm).1
  obtain ⟨hi,he⟩ := integral_rowProduct h.kernel_meas h.kernel_nonneg h.kernel_mass hU i
  have hb := integral_mono_ae (integrable_finset_sum _ hg)
    ((log_indicator hl hu hU i).add hi) (h.row_point hl.integrable hl.nonneg hU i)
  rw [integral_add' (log_indicator hl hu hU i) hi,he,integral_finset_sum _ hg] at hb
  refine le_trans (le_of_eq ?_) hb
  symm
  refine Eq.trans (sum_congr rfl (fun j hj =>
    (h.row_observable hl.integrable hl.nonneg hU i j (mem_erase.mp hj).1.symm).2.1)) ?_
  rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub (one_le_two.trans h.count),Nat.cast_one]

theorem TwoLabels.rows_sum (h : TwoLabels μ r a b) (hl : Likelihood (law μ m) r u A)
    (hu : 1 < u) (hU : MeasurableSet U) :
    (m:ℝ) * ((m:ℝ) - 1) * (∫ z in U ×ˢ Set.univ, row a b z ∂μ.prod μ) ≤
      (∫ X, logCost (r X) * countTest U X ∂law μ m) + m * μ.real U := by
  have hs := sum_le_sum (s := univ) (fun i _ => h.row_cost hl hu hU i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  refine hs.trans_eq (congrArg (· + m * μ.real U) ?_)
  rw [← integral_finset_sum univ (fun i _ => log_indicator hl hu hU i)]
  simp only [countTest,mul_sum]

end FengWangKac.Sharp
