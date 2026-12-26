import FengWangKac.LargeNumbersLaw
import FengWangKac.RenyiGaussian

/-!
# Uniform law of large numbers for the Gaussian profiles of Proposition 1.6

The cutoff, the density, and the particle count are quantified after the
constant. Only the upper Gaussian estimate is needed for this application.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

variable {f : Velocity → ℝ} {l L : ℝ}

theorem GaussianProfile.exponentialEnergy (hf : GaussianProfile l L f)
    (hl : 0 < l) (hL : 0 < L) :
    ExponentialEnergy f (2 * energyTilt (max L l⁻¹)) (gaussianMomentBound (max L l⁻¹)) := by
  have hA := le_max_left L l⁻¹
  refine ExponentialEnergy.of_gaussian (hL.trans_le hA)
    (ae_of_all _ fun v => (hf.pos v).le) hf.mass ?_
  filter_upwards [hf.upper] with v hv
  have hb : (max L l⁻¹)⁻¹ ≤ l := by
    simpa [one_div] using one_div_le_one_div_of_le (inv_pos.mpr hl) (le_max_right L l⁻¹)
  refine hv.trans (mul_le_mul hA (exp_le_exp.mpr ?_) (exp_pos _).le (hL.le.trans hA))
  rw [div_eq_inv_mul, mul_neg, ← neg_mul]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hb) (sq_nonneg _)

/-- Lemma 5.11 in the form used by the good-configuration estimate. -/
theorem law_of_large_numbers_gaussian (G H K l L : ℝ) (hK : 0 < K)
    (hl : 0 < l) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ),
      GaussianProfile l L f → FluxBounds f G H → EntropyPair F (tensorDensity f) →
      Function.support F ⊆ lowEnergy K N → ∀ R : ℝ, 0 < R →
      Integrable (fun V => testSquare (smallFluxTest f R) V * F V) ∧
      (∫ V, testSquare (smallFluxTest f R) V * F V) / N ≤
        C * R * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  let c := 2 * energyTilt (max L l⁻¹)
  let M := gaussianMomentBound (max L l⁻¹)
  have hc : 0 < c := by unfold c energyTilt; positivity
  have hM : 0 < M := by unfold M gaussianMomentBound energyTilt; positivity
  have hB : 0 < centeredFluxBound |G| |H| c M := by unfold centeredFluxBound; positivity
  obtain ⟨a, D, s⟩ := exists_squareScale hB hc hM hK
  refine ⟨largeNumbersConstant G H c M K D, ?_, ?_⟩
  · have hD := s.scale_pos
    have hZ := fixedPartitionBound_pos (centeredFluxBound G H c M) D
    unfold largeNumbersConstant squareTilt
    positivity
  intro N hN f F hf h hp hs R hR
  rw [abs_of_nonneg h.gradient_nonneg, abs_of_nonneg h.hessian_nonneg] at s
  exact h.large_numbers (hf.exponentialEnergy hl hL) s hN hK hR hp
    (ae_of_all _ fun _ hv => hs hv)

end FengWangKac
