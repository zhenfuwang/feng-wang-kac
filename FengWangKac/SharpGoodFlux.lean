import FengWangKac.SharpIntegrated
import FengWangKac.ProjectedDefectEstimate

/-!
# A uniform flux estimate on good configurations

The perpendicular and affine terms both cost at most a constant times
the sum of normalized entropy and the inverse particle number.
-/

noncomputable section
open MeasureTheory

namespace FengWangKac.Sharp

theorem good_flux_defect (G H K l L c : ℝ)
    (hK : 0 < K) (hl : 0 < l) (hL : 0 < L) (hc : 0 < c) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
        (P : Configuration N → Configuration N) {δ : ℝ}, GaussianProfile l L f →
        ContDiff ℝ (1 + 1) f → FluxBounds f G H → EntropyPair F (tensorDensity f) →
        Function.support F ⊆ lowEnergy K N → MacroCoercive f c δ →
        (∀ᵐ V ∂volume, F V ≠ 0 → V ∈ goodConfigurations f δ N) →
        HasWeakRelativeScore F f P → Integrable (dissipationDensity F P) →
        ∀ R : ℝ, 0 < R →
        integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
          ε * dissipation F P + C * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  intro ε hε
  obtain ⟨B,hB,hcost⟩ := good_flux_cost G H K l L c (ε/2) hK hl hL hc (by positivity)
  obtain ⟨D,hD,hpar⟩ := projected_defect_estimate G H l L c hl hL hc
  refine ⟨B + D, by positivity, ?_⟩
  intro N hN f F P δ hf hd h hF hs hm hgood hp hdiss R hR
  obtain ⟨U,hU,hu⟩ := hcost hN f F hf hd h hF hs R hR
  have hJ := h.smallMeanFlux_contDiff (hf.fluxWeight hl hL) hd.continuous
    (contDiff_logGradient hf.pos hd) R
  have h₁ := integrate_projected hp hN hF.integrable_left hF.nonneg hs hf.integrable h hJ hc
    hm hgood hdiss hU.integrable hu
  have h₂ := hpar hN f F hf hd h hF hs hm hgood R hR
  have hn : 0 < (N:ℝ) := by positivity
  have h₃ : (∫ V, U V * F V) / N ≤ B * (normalizedEntropy F (tensorDensity f) + 1 / N) :=
    (div_le_div_of_nonneg_right hU.estimate hn.le).trans_eq (by field_simp)
  linarith only [h₁,h₂,h₃]

end FengWangKac.Sharp
