import FengWangKac.SharpSmoothGhostTest

/-!
# Scalar specialization of the independent-copy estimate

Both expected squares appear with constants depending only on the
sublinear exponent of the likelihood. The label count is arbitrary.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {n r : ℕ} {u : Fin n → α → ℝ} {R : (Fin n → α) → ℝ} {a : ℝ}

theorem value_test (hu : ∀ i, Test (u i)) : Test (value u) :=
  Test.sum _ fun i => (hu i).comp (measurable_pi_apply i)

theorem weight_test (hu : ∀ i, Test (u i)) : Test (weight u) := by
  unfold weight
  simp only [Real.norm_eq_abs,sq_abs]
  exact Test.sum _ fun i => ((hu i).comp (measurable_pi_apply i)).pow _

def scalarConstant (r : ℕ) := 2 * (3 + 2*signConstant r)

theorem scalarConstant_pos (r : ℕ) : 0 < scalarConstant r := by
  unfold scalarConstant
  have ht := signConstant_pos r
  positivity

theorem scalar_estimate (hu : ∀ i, Test (u i)) (hR : 0 ≤ᵐ[law μ n] R)
    (hi : Integrable R (law μ n)) (hm : (∫ X, R X ∂law μ n) = 1)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    let Z := fun X => value u X - ∫ Y, value u Y ∂law μ n
    Integrable (fun X => R X ^ a * Z X ^ 2) (law μ n) ∧
      (∫ X, R X ^ a * Z X ^ 2 ∂law μ n) ≤ scalarConstant r *
        ((∫ X, R X * weight u X ∂law μ n) + ∫ X, weight u X ∂law μ n) := by
  intro Z
  have hp := power_int hi hR ha (by linarith only [har,show 0 ≤ (r:ℝ)⁻¹ by positivity])
  obtain ⟨hl,hz,h₁⟩ := left_integral (value_test hu) hp
    (hR.mono fun _ hx => Real.rpow_nonneg hx _)
  obtain ⟨ht,h₂⟩ := right_integral (weight_test hu) hi hm (signConstant r)
  have hw := double_bound u ha hr har hR hl ht
  have h₃ : 0 ≤ ∫ X, R X * weight u X ∂law μ n := by
    apply integral_nonneg_of_ae
    filter_upwards [hR] with X hx
    exact mul_nonneg hx (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨hz,(h₁.trans hw).trans (h₂.trans_le ?_)⟩
  unfold scalarConstant
  linarith only [h₃,mul_nonneg (signConstant_pos r).le h₃]

end FengWangKac.Sharp.Ghost
