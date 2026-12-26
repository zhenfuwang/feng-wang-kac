import FengWangKac.KacRoundErrorSumPointwise

/-!
# Integrated squared angular commutator

For each bounded density the total error over a compact observation
set tends to zero. A bound uniform in the density and all sufficiently
fine scales permits a second dominated convergence argument in time.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace FengWangKac

variable {N : ℕ} {K L : Set (Configuration N)} {F : Configuration N → ℝ} {C : ℝ}

theorem angularErrorSum_bound (hK : IsCompact K) (hL : IsCompact L)
    (hs : ∀ W ∈ L, Function.Injective W)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ V ∈ K, ∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L)
    (C : ℝ) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ F : Configuration N → ℝ, Integrable F →
      (∀ᵐ V ∂volume, |F V| ≤ C) → Integrable (angularErrorSum K L n F) ∧
      (∫ V, angularErrorSum K L n F V) ∈ Icc 0 B := by
  obtain ⟨G,hG,hg⟩ := angularErrorSum_majorant hK hL hs C
  refine ⟨∫ V, G V,?_⟩
  filter_upwards [hb] with n hn F hi hu
  have he := ae_of_all volume (hg n hn F hi hu)
  exact ⟨hG.mono' (angularErrorSum_measurable hK hL hs hi n).aestronglyMeasurable he,
    integral_nonneg (angularErrorSum_nonneg K L n F),
    (le_abs_self _).trans (norm_integral_le_of_norm_le hG he)⟩

theorem angularErrorSum_tendsto (hK : IsCompact K) (hL : IsCompact L)
    (hs : ∀ W ∈ L, Function.Injective W)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ V ∈ K, ∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L)
    (hi : Integrable F) (hu : ∀ᵐ V ∂volume, |F V| ≤ C) :
    Tendsto (fun n => ∫ V, angularErrorSum K L n F V) atTop (𝓝 0) := by
  obtain ⟨G,hG,hg⟩ := angularErrorSum_majorant hK hL hs C
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := fun n => angularErrorSum K L n F) (f := fun _ => (0 : ℝ)) G
    (Eventually.of_forall fun n => (angularErrorSum_measurable hK hL hs hi n).aestronglyMeasurable)
    (hb.mono fun n hn => ae_of_all volume (hg n hn F hi hu)) hG
    (angularErrorSum_ae_tendsto hL hs hb hi)
  simpa only [integral_zero] using ht

end FengWangKac
