import FengWangKac.SharpPairBad

/-!
# Entropy on the exceptional rows

The row and one-label entropy bounds control all columns except for
a single mixed moment on the square of the exceptional set.
-/

noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace FengWangKac.Sharp.Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {a : α → ℝ} {b : α × α → ℝ} {m A θ : ℝ}

namespace Data

theorem bad_entropy (h : Data μ a b m A θ) :
    m^2 * (∫ z in bad a ×ˢ univ, info a b z ∂μ.prod μ) ≤ 181*A^4 := by
  let S : Set (α × α) := bad a ×ˢ univ
  let T : Set (α × α) := bad a ×ˢ bad a
  let W := fun z : α × α => b z * minusLog (a z.2)
  let P := fun z : α × α => a z.1 * Λ (a z.2) 1
  have hs : MeasurableSet S := h.meas_bad.prod MeasurableSet.univ
  have ht : MeasurableSet T := h.meas_bad.prod h.meas_bad
  have hu : T ⊆ S := Set.prod_mono (Subset.refl _) (subset_univ _)
  have hr := (h.int_row.integrableOn (s := S)).const_mul (2:ℝ)
  have hp : IntegrableOn P S (μ.prod μ) := (h.int_a.mul_prod h.int_one).integrableOn
  have hw : IntegrableOn (T.indicator W) S (μ.prod μ) :=
    (h.int_tail.integrable_indicator ht).integrableOn
  have he : (∫ z in S, info a b z ∂μ.prod μ) ≤ ∫ z in S,
      (2 * row a b z + 6 * P z) + T.indicator W z ∂μ.prod μ := by
    refine integral_mono_ae h.int_info.integrableOn ((hr.add (hp.const_mul _)).add hw) ?_
    filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae h.zeros] with z hz he
    have H := exceptional_point (h.nonneg_b z) (h.nonneg_a _) (h.nonneg_a _) he
    have hx : ¬ ordinary (a z.1) := hz.1
    dsimp only [Pi.add_apply,P]
    rw [← mul_assoc (6:ℝ)]
    by_cases hy : ordinary (a z.2)
    · rw [if_pos hy] at H
      rw [indicator_of_notMem (show z ∉ T from fun hc => hc.2 hy)]
      exact H
    rw [if_neg hy] at H
    rw [indicator_of_mem (show z ∈ T from ⟨hx,hy⟩)]
    exact H
  change _ ≤ ∫ z in S, ((fun x => 2 * row a b x) + fun x => 6 * P x) z + T.indicator W z ∂μ.prod μ at he
  rw [integral_add (hr.add (hp.const_mul (6:ℝ))) hw,integral_add' hr (hp.const_mul (6:ℝ)),
    setIntegral_indicator ht,inter_eq_right.mpr hu,integral_const_mul,integral_const_mul] at he
  have h₀ : A^2 ≤ A^4 := pow_le_pow_right₀ h.budget (by norm_num)
  unfold S T P W at he
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg m),h.bad_row,h.bad_product,h.tail,h₀]

end Data
end FengWangKac.Sharp.Pair
