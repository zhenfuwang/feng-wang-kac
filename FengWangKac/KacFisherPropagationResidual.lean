import FengWangKac.KacFisherPropagationGeneratorLimit

/-!
# Residual for the original singular weak equation

The one-step defect splits into a regularization error and a quadratic
time error. Only a bound on the weighted input density enters the first
term. The second uses only its mass once the test, weight, and positive
regularization are fixed.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {s : ℝ} {φ F W : Configuration N → ℝ}

theorem averageRate_eq (hs : 0 < s) (hw : AllWeights W) (hφ : ContDiff ℝ ∞ φ)
    (hf : Continuous F) :
    averageRate W s φ F = ∫ V, W V * F V * regularOperator s φ V := by
  have hi (a : Choices N) :
      Integrable (fun V => W V * (pairOperator a.1 a.2 s φ V * F V)) :=
    (hw.1.mul ((pairOperator_smooth hs hφ a.1 a.2).continuous.mul hf)).integrable_of_hasCompactSupport
      hw.2.1.mul_right
  unfold averageRate average regularOperator
  rw [← integral_finset_sum _ (fun a _ => hi a),← integral_div]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  dsimp only
  rw [← mul_sum,← sum_mul]
  ring

theorem averageRate_error (hs : 0 < s) (hw : AllWeights W) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (hf : Continuous F) {A : ℝ}
    (hb : ∀ V, |W V * F V| ≤ A) :
    |averageRate W s φ F - (∫ V, kacGenerator φ V * (W V * F V))| ≤
      A * generatorError s φ := by
  have h₁ := regularOperator_integrable hs hφ hk
  have h₂ := (kacGenerator_integral φ hφ hk).1
  have hc := (hw.1.mul hf).aestronglyMeasurable (μ := volume)
  have ha : ∃ A, ∀ V, ‖W V * F V‖ ≤ A := ⟨A,fun V => by rw [Real.norm_eq_abs]; exact hb V⟩
  rw [averageRate_eq hs hw hφ hf,show (fun V => kacGenerator φ V * (W V * F V)) =
    (fun V => W V * F V * kacGenerator φ V) from funext fun V => mul_comm _ _,
    ← integral_sub (h₁.bdd_mul hc ha) (h₂.bdd_mul hc ha),← Real.norm_eq_abs,
    generatorError,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((h₁.sub' h₂).abs.const_mul A) (ae_of_all _ fun V => ?_)
  rw [← mul_sub,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb V) (abs_nonneg _)

theorem one_step_error [NeZero N] (hs : 0 < s) (hw : AllWeights W)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ∃ C > (0:ℝ), ∀ {h A : ℝ} {F : Configuration N → ℝ} {U : Choices N → Configuration N → ℝ},
      0 ≤ h → ContDiff ℝ ∞ F → (∀ V, |W V * F V| ≤ A) → OutputFamily s (N * h / 2) F U →
      |(∫ V, φ V * (W V * mix U V)) - (∫ V, φ V * (W V * F V)) -
        h * (∫ V, kacGenerator φ V * (W V * F V))| ≤
          C * h^2 * average W F + h * (A * generatorError s φ) := by
  obtain ⟨C,hC,ht⟩ := local_consistency hs hw hφ
  refine ⟨C,hC,?_⟩
  intro h A F U hh hf hb hu
  have he (G : Configuration N → ℝ) :
      (∫ V, φ V * (W V * G V)) = average W (fun V => φ V * G V) :=
    integral_congr_ae (ae_of_all _ fun V => mul_left_comm _ _ _)
  rw [he,he,← sub_add_sub_cancel _ (h * averageRate W s φ F)]
  refine (abs_add_le _ _).trans (add_le_add (ht hh hf hu) ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left (averageRate_error hs hw hφ hk hf.continuous hb) hh

end FengWangKac.KacFisherPropagation
