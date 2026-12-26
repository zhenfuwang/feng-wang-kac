import FengWangKac.IMSBound
import FengWangKac.SmoothPartitionExistence
import FengWangKac.SpatialProfile

/-!
# Closing the small-velocity estimate by a smooth partition

Uniform macroscopic coercivity first fixes the deviation threshold.
The good and exceptional estimates are then applied to the two
conditional laws whenever their masses are positive. All coefficients
are fixed before choosing the particle count and the density.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

/-- Reduction of the small-velocity term to the good-configuration
estimate with half of the relative dissipation absorbed. -/
theorem ims_of_good (G H K l L : ℝ) (hK : 0 < K) (hl : 0 < l) (hL : 0 < L)
    (hgood : ∀ c : ℝ, 0 < c → ∃ B : ℝ, 0 < B ∧
      ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
        (P : Configuration N → Configuration N) {δ : ℝ}, GaussianProfile l L f →
        ContDiff ℝ (1 + 1) f → FluxBounds f G H → EntropyPair F (tensorDensity f) →
        Function.support F ⊆ lowEnergy K N → MacroCoercive f c δ →
        (∀ᵐ V ∂volume, F V ≠ 0 → V ∈ goodConfigurations f δ N) →
        HasWeakRelativeScore F f P → Integrable (dissipationDensity F P) →
        ∀ R : ℝ, 1 ≤ R →
        integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
          (1 / 2 : ℝ) * dissipation F P + B * R * (normalizedEntropy F (tensorDensity f) + 1 / N)) :
    ∃ A : ℝ, 0 < A ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f →
      ContDiff ℝ (1 + 1) f → FluxBounds f G H → EntropyPair F (tensorDensity f) →
      Function.support F ⊆ lowEnergy K N → HasWeakRelativeScore F f P →
      Integrable (dissipationDensity F (absoluteScore f P)) → ∀ R : ℝ, 1 ≤ R →
      integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
        (1 / 2 : ℝ) * dissipation F P + A * R * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  obtain ⟨c,hc,δ,hδ,hmacro⟩ := uniform_macro_coercivity hl hL
  obtain ⟨C,hC,hpart⟩ := exists_smoothPartition hδ
  obtain ⟨B,hB,h₀⟩ := hgood c hc
  obtain ⟨D,hD,h₁⟩ := exceptional_defect_estimate G H K l L δ (1 / 2) hK.le hl hL hδ (by norm_num)
  let A := max B D
  have hA : 0 < A := hB.trans_le (le_max_left _ _)
  refine ⟨2 * C + 2 * A, by positivity, fun {N} hN f F P hf hcont hb hF hs hp ha R hR => ?_⟩
  obtain ⟨ρ,σ,s⟩ := hpart hN f
  have hg := contDiff_logGradient hf.pos hcont
  have hJ := hf.meanFlux_regular hl hL hcont hb
  have hJR := hb.smallMeanFlux_contDiff (hf.fluxWeight hl hL) hcont.continuous hg R
  have hd (i j : Fin N) (hne : i ≠ j) :
      Integrable (fun V => directedDefect f (V i) (V j) * F V) :=
    hp.integrable_directed hF.integrable_left hF.nonneg hs hb hne
  obtain ⟨hr,hz⟩ := hp.remainder_zero hs hg hb hd
  obtain ⟨hv,ht⟩ := spatial_integrability hp hf.pos hF.integrable_left hs hb hJ hd
  have hi := (dissipation_balance hf.pos ha ht hv hr hz).1
  obtain ⟨hi₀,hi₁,_⟩ := s.dissipation_le hF hs hg.continuous hp hi
  have hr' := zero_lt_one.trans_le hR
  refine s.combine hN hC.le hA.le hR hF hs hb hp hi hJR ?_ ?_
  · intro hρ
    have he := imsDensity_entropyPair hF s.smooth₀.continuous s.square_sum hρ
    have hscore := hp.ims hF.integrable_left hs hg.continuous s.smooth₀
    have hsup : ∀ᵐ V ∂volume, imsDensity ρ F V ≠ 0 → V ∈ goodConfigurations f δ N :=
      ae_of_all _ fun V hv => s.support₀ ((imsDensity_support ρ F hv).2)
    have hest := h₀ hN f _ _ hf hcont hb he (imsDensity_lowEnergy ρ hs) (hmacro f hf)
      hsup hscore hi₀ R hR
    have hne := he.entropy_nonneg
    exact hest.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left B D) hr'.le) (by positivity)))
  · intro hσ
    have he := imsDensity_entropyPair hF s.smooth₁.continuous
      (fun V => (add_comm _ _).trans (s.square_sum V)) hσ
    have hscore := hp.ims hF.integrable_left hs hg.continuous s.smooth₁
    have hsup : Function.support (imsDensity σ F) ⊆ badConfigurations f δ N :=
      fun _ hv => s.support₁ ((imsDensity_support σ F hv).2)
    have hest := h₁ hN f _ _ hf hcont.continuous hg hb he (imsDensity_lowEnergy σ hs)
      hsup hscore hi₁ R hr'
    have hne := he.entropy_nonneg
    have hDA : D ≤ A * R := (le_max_right B D).trans (le_mul_of_one_le_right hA.le hR)
    exact hest.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hDA (by positivity)))

end FengWangKac
