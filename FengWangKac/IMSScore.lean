import FengWangKac.IMSAlgebra
import FengWangKac.IMSEntropy

/-!
# Weak scores of the localized densities

The distributional identity is tested on the original law with a test
field multiplied by the square of the cutoff. Moving its derivative to
the score proves the identity for each normalized branch. No logarithm
of a cutoff or positive lower bound on a branch mass is needed.
-/

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace ContDiff

namespace FengWangKac

variable {N : ℕ} {F G ρ σ : Configuration N → ℝ} {K : ℝ}
  {P : Configuration N → Configuration N} {f : Velocity → ℝ}

theorem imsDensity_support (ρ F : Configuration N → ℝ) :
    Function.support (imsDensity ρ F) ⊆ Function.support F ∩ Function.support ρ := by
  intro V hv
  exact ⟨fun h => hv (by simp [imsDensity, localizedDensity, h]),
    fun h => hv (by simp [imsDensity, localizedDensity, h])⟩

theorem imsDensity_integrable (hF : Integrable F) (hs : Function.support F ⊆ lowEnergy K N)
    (hr : Continuous ρ) : Integrable (imsDensity ρ F) :=
  (integrable_mul_lowEnergy hF hs (hr.pow 2)).div_const _

theorem imsDensity_weighted (h : EntropyPair F G) (hr : Continuous ρ)
    (he : ∀ V, ρ V ^ 2 + σ V ^ 2 = 1) :
    ∀ᵐ V ∂volume, imsMass ρ F * imsDensity ρ F V = ρ V ^ 2 * F V := by
  by_cases hz : imsMass ρ F = 0
  · filter_upwards [imsMass_zero h hr he hz] with V hv
    rw [hz, zero_mul]
    exact hv.symm
  exact ae_of_all _ fun _ => mul_div_cancel₀ _ hz

private theorem norm_support {E : Type*} [NormedAddCommGroup E] (X : Configuration N → E) :
    Function.support (fun V => ‖X V‖) ⊆ Function.support X := by
  intro V h hz
  exact h (by simp [hz])

private theorem score_integrable (hp : HasWeakRelativeScore F f P) (hF : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) (hr : ContDiff ℝ ∞ ρ) (i : Fin N) :
    Integrable (fun V => imsDensity ρ F V • imsScore ρ P V i) := by
  let Y (V : Configuration N) := F V • P V i
  have hi : Integrable Y := hp.integrable i
  have hY : Function.support Y ⊆ lowEnergy K N := by
    intro V hv
    exact hs (fun hz => hv (by simp [Y, hz]))
  have h₁ : Integrable (fun V => ρ V ^ 2 • Y V) := by
    refine (integrable_mul_lowEnergy hi.norm ((norm_support Y).trans hY)
      (hr.continuous.pow 2)).mono'
        ((hr.continuous.pow 2).aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
    exact ae_of_all _ fun V => by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  let Z := fun V => (2 * ρ V) • particleGradient ρ i V
  have hZ : Continuous Z := (continuous_const.mul hr.continuous).smul
    (contDiff_particleGradient hr i).continuous
  have h₂ : Integrable (fun V => F V • Z V) := by
    refine (integrable_mul_lowEnergy hF.norm ((norm_support F).trans hs) hZ.norm).mono'
      (hF.aestronglyMeasurable.smul hZ.aestronglyMeasurable) ?_
    exact ae_of_all _ fun V => by rw [norm_smul, mul_comm]
  refine ((h₁.add h₂).fun_smul (imsMass ρ F)⁻¹).congr (ae_of_all _ fun V => ?_)
  simp only [imsDensity, localizedDensity, div_eq_inv_mul, mul_smul, Pi.add_apply, Y, Z]
  rw [smul_comm (ρ V ^ 2) (F V), smul_comm (ρ V ^ 2) (F V), imsScore_square]
  module

/-- The cutoff product rule is valid for an arbitrary weak score. -/
theorem HasWeakRelativeScore.ims (hp : HasWeakRelativeScore F f P) (hF : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) (hg : Continuous (logGradient f))
    (hr : ContDiff ℝ ∞ ρ) : HasWeakRelativeScore (imsDensity ρ F) f (imsScore ρ P) := by
  refine ⟨score_integrable hp hF hs hr, fun i X hX _ => ?_⟩
  let Y := fun V => (ρ * ρ) V • X V
  have hY : ContDiff ℝ 1 Y :=
    ((hr.of_le (by simp)).mul (hr.of_le (by simp))).smul hX
  let A := fun V => (particleDivergence Y i V + ⟪Y V, logGradient f (V i)⟫_ℝ) * F V
  let B := fun V => ⟪P V i, Y V⟫_ℝ * F V
  let T := fun V => ⟪(2 * ρ V) • particleGradient ρ i V, X V⟫_ℝ * F V
  have ha : Integrable A := integrable_mul_lowEnergy hF hs
    ((continuous_particleDivergence hY i).add (hY.continuous.inner (hg.comp (continuous_apply i))))
  obtain ⟨C,hC⟩ := (lowEnergy_isCompact K N).exists_bound_of_continuousOn hY.continuous.continuousOn
  have hb : Integrable B := hp.integrable_pairing hs i hY.continuous.aestronglyMeasurable hC
  have ht : Integrable T := integrable_mul_lowEnergy hF hs
    (((continuous_const.mul hr.continuous).smul
      (contDiff_particleGradient hr i).continuous).inner hX.continuous)
  have he : (∫ V, A V) = -(∫ V, B V) := hp.test hs i hY
  have hd := hr.differentiable (by simp)
  have he₀ (V) :
      (particleDivergence X i V + ⟪X V, logGradient f (V i)⟫_ℝ) * imsDensity ρ F V =
        (A V - T V) / imsMass ρ F := by
    unfold A T Y
    rw [particleDivergence_smul ((hd V).mul (hd V)) (hX.differentiable le_rfl V),
      ims_particleGradient_square hd, real_inner_smul_left (X V), Pi.mul_apply,
      imsDensity, localizedDensity]
    ring
  have he₁ (V) : ⟪imsScore ρ P V i, X V⟫_ℝ * imsDensity ρ F V =
      (B V + T V) / imsMass ρ F := by
    unfold B T Y
    rw [imsDensity, localizedDensity, ← mul_div_assoc, ← mul_assoc, mul_comm _ (ρ V ^ 2),
      ← real_inner_smul_left, imsScore_square, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, Pi.mul_apply]
    ring
  simp_rw [he₀, he₁, integral_div, integral_sub ha ht, integral_add hb ht, he]
  ring

end FengWangKac
