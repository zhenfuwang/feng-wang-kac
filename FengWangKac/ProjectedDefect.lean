import FengWangKac.ProjectedDefectEstimate
import FengWangKac.ParallelReduction

/-!
# The small-velocity defect on good configurations

Lemma 5.13 of Feng and Wang. Combining the projection estimate, the law
of large numbers and Lemma 5.12 gives a bound for every positive radius.
Below radius 1/2 the truncated test vanishes identically.
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace

namespace FengWangKac

/-- The good-configuration estimate for any positive radius. -/
theorem good_defect_estimate_all_radii (G H K l L c : ℝ)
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
          ε * dissipation F P + C * R * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  intro ε hε
  obtain ⟨A,hA,h₁⟩ := small_velocity_good_reduction G H K l L c hK hl hL hc ε hε
  obtain ⟨D,hD,h₂⟩ := projected_defect_estimate G H l L c hl hL hc
  refine ⟨A + 2 * D, by positivity, ?_⟩
  intro N hN f F P δ hf hcont h hF hs hm hgood hp hd R hR
  have hent := hF.entropy_nonneg
  by_cases hr : 2 * R ≤ 1
  · have hz (V : Configuration N) (i : Fin N) : smallFluxTest f R V i = 0 :=
      smallFluxTest_zero hR (hr.trans (bracket_ge_one _))
    change -(∑ i, ∫ V, ⟪P V i, smallFluxTest f R V i⟫_ℝ * F V) / N ≤ _
    simp only [hz, inner_zero_right, zero_mul, integral_zero, sum_const_zero, neg_zero, zero_div]
    have hdis := dissipation_nonneg hF.nonneg P
    positivity
  have hh := h₁ hN f F P hf hcont.continuous (contDiff_logGradient hf.pos hcont) h hF
    hs hm hgood hp hd R hR
  have hb := h₂ hN f F hf hcont h hF hs hm hgood R hR
  have haux : D ≤ 2 * D * R := by
    rw [mul_comm 2, mul_assoc]
    exact le_mul_of_one_le_right hD.le (le_of_not_ge hr)
  have haux' := mul_le_mul_of_nonneg_right haux (add_nonneg hent (by positivity : 0 ≤ 1 / (N : ℝ)))
  linarith only [hh,hb,haux']

/-- Lemma 5.13 in the radius range used for the IMS partition. -/
theorem good_defect_estimate (G H K l L c : ℝ)
    (hK : 0 < K) (hl : 0 < l) (hL : 0 < L) (hc : 0 < c) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
        (P : Configuration N → Configuration N) {δ : ℝ}, GaussianProfile l L f →
        ContDiff ℝ (1 + 1) f → FluxBounds f G H → EntropyPair F (tensorDensity f) →
        Function.support F ⊆ lowEnergy K N → MacroCoercive f c δ →
        (∀ᵐ V ∂volume, F V ≠ 0 → V ∈ goodConfigurations f δ N) →
        HasWeakRelativeScore F f P → Integrable (dissipationDensity F P) →
        ∀ R : ℝ, 1 ≤ R →
        integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
          ε * dissipation F P + C * R * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := good_defect_estimate_all_radii G H K l L c hK hl hL hc ε hε
  refine ⟨C,hC,?_⟩
  intro N hN f F P δ hf hcont hb hF hs hm hgood hp hd R hR
  exact h hN f F P hf hcont hb hF hs hm hgood hp hd R (zero_lt_one.trans_le hR)

end FengWangKac
