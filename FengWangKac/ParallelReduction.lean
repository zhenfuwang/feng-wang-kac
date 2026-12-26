import FengWangKac.ParallelBound
import FengWangKac.LargeNumbersGaussian
import FengWangKac.FluxRewriteMean

/-!
# Good configurations after the law of large numbers

Combining Lemmas 5.10 and 5.11 leaves only the parallel defect from
Lemma 5.12. The constant multiplying the entropy is uniform in the
particle count, the density, and the truncation radius.
-/

noncomputable section
open MeasureTheory

namespace FengWangKac

/-- Reduction of the small-velocity estimate on the good branch. The
covariance lower bound can be chosen using `uniform_macro_coercivity`. -/
theorem small_velocity_good_reduction (G H K l L c : ℝ)
    (hK : 0 < K) (hl : 0 < l) (hL : 0 < L) (hc : 0 < c) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
        (P : Configuration N → Configuration N) {δ : ℝ}, GaussianProfile l L f →
        Continuous f → ContDiff ℝ 1 (logGradient f) → FluxBounds f G H →
        EntropyPair F (tensorDensity f) → Function.support F ⊆ lowEnergy K N →
        MacroCoercive f c δ → (∀ᵐ V ∂volume, F V ≠ 0 → V ∈ goodConfigurations f δ N) →
        HasWeakRelativeScore F f P → Integrable (dissipationDensity F P) →
        ∀ R : ℝ, 0 < R →
        integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
          ε * dissipation F P + parallelDefect f R F +
            C * R * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  obtain ⟨D,hD,hq⟩ := law_of_large_numbers_gaussian G H K l L hK hl hL
  intro ε hε
  refine ⟨1 / (4 * ε * c) * D, by positivity, ?_⟩
  intro N hN f F P δ hf hcont hg h hF hs hm hgood hp hd R hR
  have hJ := h.smallMeanFlux_contDiff (hf.fluxWeight hl hL) hcont hg R
  have hb := hp.first_bound hN hF.integrable_left hF.nonneg hs hf.integrable
    h hJ hc hm hgood hd hε
  refine hb.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (hq hN f F hf h hF hs R hR).2 (by positivity :
    0 ≤ 1 / (4 * ε * c))).trans_eq ?_
  ring

end FengWangKac
