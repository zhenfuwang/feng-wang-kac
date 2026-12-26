import FengWangKac.SharpPairTailCost

/-!
# One-label control of the negative logarithm
-/

noncomputable section
open MeasureTheory Real Finset
open scoped Classical
namespace FengWangKac.Sharp.Pair
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m q : ℕ} {a : α → ℝ} {b : α × α → ℝ} {r : (Fin m → α) → ℝ} {u A : ℝ}

theorem exceptional_count (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x)
    (hi : Integrable (fun x => Λ (a x) 1) μ) (hd : (m:ℝ) * (∫ x, Λ (a x) 1 ∂μ) ≤ A) :
    (m:ℝ) * μ.real (bad a) ≤ 18*A := by
  have hh : (∫ _ in bad a, (1:ℝ) ∂μ) ≤ ∫ x, 18 * Λ (a x) 1 ∂μ := by
    refine (setIntegral_mono_on (integrable_const _)
      (hi.const_mul 18).integrableOn (bad_measurable ha) (fun x hx =>
      (le_add_of_nonneg_right (ha₀ x)).trans (exceptional (ha₀ x) hx))).trans ?_
    exact setIntegral_le_integral (hi.const_mul 18) (ae_of_all _ fun x =>
      mul_nonneg (by norm_num) (lambda_pos_ref (ha₀ x) one_pos))
  rw [setIntegral_const,smul_eq_mul,mul_one,integral_const_mul] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m),hd]

theorem tailSquare_int (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x) :
    Integrable (fun x => a x * tailSquare a x) μ ∧
      (∫ x, a x * tailSquare a x ∂μ) ≤ 4 * μ.real (bad a) := by
  have hf := (integrable_const (μ := μ) (4:ℝ)).indicator (bad_measurable ha)
  have hu (x) : a x * tailSquare a x ≤ (bad a).indicator (fun _ => (4:ℝ)) x := by
    by_cases hx : x ∈ bad a
    · rw [tailSquare,Set.indicator_of_mem hx,Set.indicator_of_mem hx]
      exact minusLog_square (ha₀ x)
    simp [tailSquare,hx]
  have hi : Integrable (fun x => a x * tailSquare a x) μ := by
    refine hf.mono' (ha.mul (tailSquare_measurable ha)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (ha₀ x) (tailSquare_nonneg a x))]
    exact hu x
  refine ⟨hi,(integral_mono hi hf hu).trans_eq ?_⟩
  rw [integral_indicator (bad_measurable ha),setIntegral_const,smul_eq_mul,mul_comm]

theorem one_cost (ht : LabelTests μ r a b) (hl : Likelihood (law μ m) r u A)
    (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x) (i : Fin m) :
    Integrable (fun X => r X * tailSquare a (X i)) (law μ m) ∧
    (∫ X, r X * tailSquare a (X i) ∂law μ m) ≤ 4 * μ.real (bad a) := by
  have hs := ae_of_all μ ha₀
  have hp := weighted_map hl.integrable hl.nonneg ht.int_a hs (measurable_pi_apply i)
    (ht.one i)
  have he := weighted_observable hl.integrable hl.nonneg ht.int_a hs hp (tailSquare_measurable ha)
  have hh := tailSquare_int (μ := μ) ha ha₀
  exact ⟨he.1.mpr hh.1,he.2.trans_le hh.2⟩

end FengWangKac.Sharp.Pair
