import FengWangKac.KacAngularEstimateBounds
import FengWangKac.KacAngularEstimateIntegral
import FengWangKac.KacRoundErrorSum

/-!
# Spatial entropy inequality for the regularized Kac equation

The coefficient of the diagonal cutoff energy is independent of the
density and both approximation indices. For each diagonal cutoff the
remaining commutator error is eventually bounded uniformly over the
whole Gaussian class and tends to zero for every fixed density.
-/

noncomputable section
open MeasureTheory Real Filter
open scoped ContDiff Topology

namespace FengWangKac

open KacAngularEstimate SmoothParticle

variable {N : ℕ} {ψ : ℝ → ℝ} {δ C c D d : ℝ}

/-- The two errors are removed in order, first sending the convolution
scale to zero, then letting the diagonal cutoff tend to one. -/
theorem angular_weighted_estimate (hn : 0 < N) (hδ : 0 < δ)
    (hcψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Set.Icc 0 1)
    (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d) :
    ∃ M : ℝ, ∀ m : ℕ, ∃ E : ℕ → (Configuration N → ℝ) → ℝ, ∃ B : ℝ,
      (∀ᶠ n in atTop, ∀ F : Configuration N → ℝ, Integrable F →
        (∀ᵐ W ∂volume, d * exp (-D * energy W) ≤ F W ∧ F W ≤ C * exp (-c * energy W)) →
        E n F ∈ Set.Icc 0 B ∧
        (1-δ) * (∫ V, localEntropyWeight ψ m V *
          dissipationDensity (roundMollify n F) (field (roundMollify n F)) V) ≤
          roundEntropyRate (localEntropyWeight ψ m) n F +
            M * (∫ V : Configuration N, cutoffEnergy ψ (diagonalCutoff m) V) + E n F) ∧
      ∀ F : Configuration N → ℝ, Integrable F →
        (∀ᵐ W ∂volume, d * exp (-D * energy W) ≤ F W ∧ F W ≤ C * exp (-c * energy W)) →
        Tendsto (fun n => E n F) atTop (𝓝 0) := by
  obtain ⟨l,hl,H,hg⟩ := uniform_bounds N hk hC hc hD hd
  let R := (1 / δ + 1) / l
  have hR : 0 < R := by unfold R; positivity
  refine ⟨(1 / δ + 1) * 4 * H ^ 2 * C,fun m => ?_⟩
  let K := tsupport (localEntropyWeight (N := N) ψ m)
  have hK : IsCompact K := localEntropyWeight_compact hk m
  obtain ⟨L,hL,_,hs,hbuf⟩ := exists_particle_buffer hK (localEntropyWeight_distinct ψ m)
  obtain ⟨B,hB⟩ := angularErrorSum_bound hK hL hs hbuf C
  refine ⟨fun n F => R * ∫ V, angularErrorSum K L n F V,R * B,?_,?_⟩
  · filter_upwards [hB,hbuf] with n hnb hn' F hi hf
    obtain ⟨he,h₀,h₁⟩ := hnb F hi (envelope_abs hC hc hd hf)
    refine ⟨⟨mul_nonneg hR.le h₀,mul_le_mul_of_nonneg_left h₁ hR.le⟩,?_⟩
    exact integrated hn hδ hcψ hk hb hi (roundMollify_positive hC hc hD hd hi hf n)
      hC hl (hg F hi hf n m) hL hs hn' he
  · intro F hi hf
    have ht := angularErrorSum_tendsto hK hL hs hbuf hi (envelope_abs hC hc hd hf)
    simpa only [mul_zero] using ht.const_mul R

end FengWangKac
