import FengWangKac.SharpDualGroups
import FengWangKac.ParticleScoreUnique

/-! # Extending tests in the passive labels by disintegration -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff
namespace FengWangKac.Sharp.DualFlux.Split

variable {N n m : ℕ} (e : Split N n m) {b : Configuration N → ℝ}

theorem passive_integral (a : Configuration n → ℝ)
    (hi : Integrable (fun V => a (passive e V) * b V)) :
    (∫ V, a (passive e V) * b V) =
      ∫ X, a X * ∫ Y, b (joinBlocks e (X,Y)) := by
  have hp := measurePreserving_joinBlocks e
  have hu := hp.integrable_comp_of_integrable hi
  rw [← hp.integral_comp' (fun V => a (passive e V) * b V)]
  simp only [Function.comp_def,passive_join] at hu ⊢
  rw [Measure.volume_eq_prod] at hu ⊢
  rw [integral_prod _ hu]
  simp_rw [integral_const_mul]

theorem passive_ae_zero (hi : Integrable b)
    (h : ∀ a : Configuration n → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      (∫ V, a (passive e V) * b V) = 0) :
    (fun X => ∫ Y, b (joinBlocks e (X,Y))) =ᵐ[volume] (fun _ => 0) := by
  have hu := (measurePreserving_joinBlocks e).integrable_comp_of_integrable hi
  rw [Measure.volume_eq_prod] at hu
  apply ae_eq_of_integral_contDiff_smul_eq hu.integral_prod_left.locallyIntegrable
    (integrable_zero _ _ _).locallyIntegrable
  intro a ha hk
  have hv : Integrable (fun V => a (passive e V) * b V) := by
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous ha.continuous
    exact hi.bdd_mul (ha.continuous.comp (passive_smooth e).continuous).aestronglyMeasurable
      ⟨C,fun V => hC _⟩
  simpa only [smul_eq_mul,Function.comp_def,mul_zero,integral_zero] using
    (passive_integral e a hv).symm.trans (h _ ha hk)

theorem passive_extension (hi : Integrable b)
    (h : ∀ a : Configuration n → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      (∫ V, a (passive e V) * b V) = 0)
    (a : Configuration n → ℝ) (ha : Integrable (fun V => a (passive e V) * b V)) :
    (∫ V, a (passive e V) * b V) = 0 := by
  rw [passive_integral e a ha]
  refine Eq.trans (integral_congr_ae ?_) (integral_zero (μ := volume) (G := ℝ))
  filter_upwards [passive_ae_zero e hi h] with X hx
  rw [hx,mul_zero]

end FengWangKac.Sharp.DualFlux.Split
