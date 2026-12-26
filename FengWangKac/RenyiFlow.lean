import FengWangKac.Reduction

/-!
# Uniform entropy for a localized flow under relaxation hypotheses

This applies Lemmas 6.1 and 6.2 to the conditional reduction of Theorem 1.5.
The only extra hypothesis beyond the finite-time reduction is the one-particle
entropy dissipation estimate. At particle count one the initial-time comparison
suffices without a positive logarithmic cutoff.
-/

noncomputable section
open Real MeasureTheory Set

namespace FengWangKac.LocalizedFlow

variable {L l U C c D d : ℝ}

/-- Constants are independent of the particle count and the observation time. -/
theorem uniformTimePointwise (hL : 0 < L) (hl : 0 < l) (hU : 0 < U)
    (hC : 0 ≤ C) (hc : 0 < c) (hD : 0 ≤ D) (hd : 0 < d) :
    ∃ K > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ u : LocalizedFlow n,
      u.Estimates L l U C c →
      EquilibriumRelaxation D d (fun t => velocityEntropy (u.f t) maxwellian) →
      ∀ t, 0 ≤ t → u.fullEntropy t ≤ K * exp (-b * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨B, hB, β, hβ, hcomp⟩ := maxwellian_entropy_comparison hl hU hD hd
  obtain ⟨K, hK, b, hb, hbound⟩ := uniformTimeEntropyBound (rateConstant_pos hL l hU C c) hB hβ
  refine ⟨max K B, hK.trans_le (le_max_left _ _), b, hb, ?_⟩
  intro n hn u h hrelax t ht
  have hcompare := hcomp hn u.F u.f h.profile (h.entropyPair hn hl hU) h.contract hrelax
  by_cases hn' : 2 ≤ n
  · exact (hbound (N := n) hn u.fullEntropy (u.finiteTime hn' hL hl hU hC hc h)
      hcompare t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  have hinit : normalizedEntropy (u.F 0) (tensorDensity (u.f 0)) = 0 := by
    rw [h.product_initial, reference, normalizedEntropy_self]
  have hzero := hcompare 0 t le_rfl ht
  rw [hinit, mul_zero, zero_add, Real.zero_rpow (by norm_num : (2 / 5 : ℝ) ≠ 0),
    mul_zero, exp_zero, mul_one] at hzero
  rw [show (n : ℝ) = 1 by exact_mod_cast (show n = 1 by omega), log_one,
    Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0), mul_zero, exp_zero, mul_one]
  exact hzero.trans (le_max_right _ _)

/-- The supremum in Theorem 1.5. -/
theorem uniformTime (hL : 0 < L) (hl : 0 < l) (hU : 0 < U)
    (hC : 0 ≤ C) (hc : 0 < c) (hD : 0 ≤ D) (hd : 0 < d) :
    ∃ K > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ u : LocalizedFlow n,
      u.Estimates L l U C c →
      EquilibriumRelaxation D d (fun t => velocityEntropy (u.f t) maxwellian) →
      sSup (u.fullEntropy '' Ici 0) ≤ K * exp (-b * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨K, hK, b, hb, hbound⟩ := uniformTimePointwise hL hl hU hC hc hD hd
  refine ⟨K, hK, b, hb, ?_⟩
  intro n hn u h hrelax
  apply csSup_le ((nonempty_Ici (a := (0 : ℝ))).image _)
  rintro x ⟨t, ht, rfl⟩
  exact hbound hn u h hrelax t ht

end FengWangKac.LocalizedFlow
