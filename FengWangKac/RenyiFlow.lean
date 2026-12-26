import FengWangKac.Reduction
import FengWangKac.RenyiEquilibrium

/-!
# Uniform entropy for a localized flow under relaxation hypotheses

This applies Lemmas 6.1 and 6.2 to the conditional reduction of Theorem 1.5.
The additional hypotheses are Gaussian bounds, Maxwellian contraction and
the one-particle entropy dissipation estimate.
-/

noncomputable section
open Real MeasureTheory Set

namespace FengWangKac.LocalizedFlow

/-- Uniform-in-time bound with the comparison hypothesis discharged. The
constants in the Gaussian bounds and the relaxation estimate are uniform in
the particle count. -/
theorem uniformTime_of_relaxation {L A a C c l U D d : ℝ}
    (hL : 0 < L) (hA : 2 ≤ A) (ha : a ∈ Ioc (0 : ℝ) 2)
    (hC : 0 ≤ C) (hc : 0 < c) (hl : 0 < l) (hU : 0 < U) (hD : 0 ≤ D) (hd : 0 < d) :
    ∃ K > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {n : ℕ}, 2 ≤ n → ∀ u : LocalizedFlow n,
      u.Estimates L A a C c →
      (∀ t, 0 ≤ t → ∀ᵐ v ∂volume, l * exp (-U * ‖v‖ ^ 2) ≤ u.f t v) →
      (∀ t, 0 ≤ t → ∀ᵐ v ∂volume, u.f t v ≤ U * exp (-l * ‖v‖ ^ 2)) →
      (∀ s t, 0 ≤ s → s ≤ t → MaxwellianEntropyContraction (u.F s) (u.F t)) →
      EquilibriumRelaxation D d (fun t => velocityEntropy (u.f t) maxwellian) →
      sSup (u.fullEntropy '' Ici 0) ≤ K * exp (-b * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨B, hB, β, hβ, hcomp⟩ := maxwellian_entropy_comparison hl hU hD hd
  obtain ⟨K, hK, b, hb, hbound⟩ := uniformTime hL hA ha hC hc hB hβ
  refine ⟨K, hK, b, hb, ?_⟩
  intro n hn u h hlow hup hcontract hrelax
  have hf (t : ℝ) (ht : 0 ≤ t) : GaussianProfile l U (u.f t) :=
    ⟨⟨h.positive t ht, h.mass t ht⟩, hlow t ht, hup t ht⟩
  have hF (t : ℝ) (ht : 0 ≤ t) : EntropyPair (u.F t) (tensorDensity (u.f t)) :=
    ⟨h.kac.nonneg t ht, ae_of_all _ (tensorDensity_pos (h.positive t ht)),
      h.kac.mass t ht, tensorDensity_mass_one (h.mass t ht), h.full_int t ht⟩
  exact hbound hn u h (hcomp (by omega : 0 < n) u.F u.f hf hF hcontract hrelax)

end FengWangKac.LocalizedFlow
