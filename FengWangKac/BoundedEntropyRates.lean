import FengWangKac.BoundedEntropyRatesFinite
import FengWangKac.DirectDissipation

/-!
# Uniform entropy and marginal rates from the integrated inequality

A finite-time estimate and the Maxwellian comparison give the uniform
rate for every positive particle count. Constants are chosen before the
two solutions, the observation time and the marginal order. For classical
Landau data the one-particle relaxation is a consequence of the entropy
identity and the Gaussian dissipation estimate.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.LocalizedFlow.BoundedEntropyEstimates

variable {L l U C c D d : ℝ}

/-- The finite entropy and marginal rates together. -/
theorem finite_rates (hL : 0 < L) (hl : 0 < l) (hU : 0 < U)
    (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ s : LocalizedFlow n,
      s.BoundedEntropyEstimates L l U C c → ∀ t : ℝ, 0 ≤ t →
      s.fullEntropy t ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        s.marginalDistance hkn t ≤ 2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  refine ⟨_, allCountConstant_pos L hl hU C c, ?_⟩
  intro n hn s h t ht
  exact ⟨finiteTimeAll hn hL hl hU hC hc h t ht,
    fun {_} hk hkn => finiteTimeMarginal hk hkn hL hl hU hC hc h t ht⟩

/-- The one-particle relaxation estimate is the only extra input to
the uniform-in-time comparison. -/
theorem uniformTimePointwise (hL : 0 < L) (hl : 0 < l) (hU : 0 < U)
    (hC : 0 ≤ C) (hc : 0 < c) (hD : 0 ≤ D) (hd : 0 < d) :
    ∃ K > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ s : LocalizedFlow n,
      s.BoundedEntropyEstimates L l U C c →
      EquilibriumRelaxation D d (fun t => velocityEntropy (s.f t) maxwellian) →
      ∀ t, 0 ≤ t → s.fullEntropy t ≤ K * exp (-b * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨B, hB, β, hβ, hcomp⟩ := maxwellian_entropy_comparison hl hU hD hd
  obtain ⟨K, hK, b, hb, hbound⟩ := uniformTimeEntropyBound (allCountConstant_pos L hl hU C c) hB hβ
  refine ⟨K, hK, b, hb, ?_⟩
  intro n hn s h hr
  exact hbound hn s.fullEntropy (finiteTimeAll hn hL hl hU hC hc h)
    (hcomp hn s.F s.f h.profile (h.entropyPair hn hl hU) h.contract hr)

/-- Theorem 1.5 with one prefactor and one decay constant for the
entropy estimate and every marginal. -/
theorem uniform_rates (hL : 0 < L) (hl : 0 < l) (hU : 0 < U)
    (hC : 0 ≤ C) (hc : 0 < c) (hD : 0 ≤ D) (hd : 0 < d) :
    ∃ K > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ s : LocalizedFlow n,
      s.BoundedEntropyEstimates L l U C c →
      EquilibriumRelaxation D d (fun t => velocityEntropy (s.f t) maxwellian) →
      sSup (s.fullEntropy '' Ici 0) ≤ K * exp (-b * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        sSup (s.marginalDistance hkn '' Ici 0) ≤
          K * √(k : ℝ) * exp (-b * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨K, hK, b, hb, hbound⟩ := uniformTimePointwise hL hl hU hC hc hD hd
  refine ⟨max K (2 * √K), hK.trans_le (le_max_left _ _), b / 2, half_pos hb, ?_⟩
  intro n hn s h hr
  have hh := hbound hn s h hr
  have hlog := Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast hn)
  constructor
  · apply csSup_le ((nonempty_Ici (a := (0 : ℝ))).image _)
    rintro _ ⟨t, ht, rfl⟩
    refine (hh t ht).trans ?_
    gcongr
    · exact le_max_left _ _
    · exact half_le_self hb.le
  · intro k hk hkn
    apply csSup_le ((nonempty_Ici (a := (0 : ℝ))).image _)
    rintro _ ⟨t, ht, rfl⟩
    have hm := marginalRateOfEntropyBound hK.le (hh t ht) (h.marginal hl hU hk hkn t ht)
    rw [show -b * (log n) ^ (1 / 5 : ℝ) / 2 = -(b / 2) * (log n) ^ (1 / 5 : ℝ)
      by ring] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (sqrt_nonneg _)) (exp_pos _).le)

/-- The entropy supremum in Theorem 1.5. -/
theorem uniformTime (hL : 0 < L) (hl : 0 < l) (hU : 0 < U)
    (hC : 0 ≤ C) (hc : 0 < c) (hD : 0 ≤ D) (hd : 0 < d) :
    ∃ K > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ s : LocalizedFlow n,
      s.BoundedEntropyEstimates L l U C c →
      EquilibriumRelaxation D d (fun t => velocityEntropy (s.f t) maxwellian) →
      sSup (s.fullEntropy '' Ici 0) ≤ K * exp (-b * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨K, hK, b, hb, hbound⟩ := uniformTimePointwise hL hl hU hC hc hD hd
  refine ⟨K, hK, b, hb, ?_⟩
  intro n hn s h hr
  apply csSup_le ((nonempty_Ici (a := (0 : ℝ))).image _)
  rintro _ ⟨t, ht, rfl⟩
  exact hbound hn s h hr t ht

/-- The marginal supremum in Theorem 1.5. -/
theorem uniformTimeMarginal (hL : 0 < L) (hl : 0 < l) (hU : 0 < U)
    (hC : 0 ≤ C) (hc : 0 < c) (hD : 0 ≤ D) (hd : 0 < d) :
    ∃ K > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {n k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
      ∀ s : LocalizedFlow n, s.BoundedEntropyEstimates L l U C c →
      EquilibriumRelaxation D d (fun t => velocityEntropy (s.f t) maxwellian) →
      sSup (s.marginalDistance hkn '' Ici 0) ≤
        K * √(k : ℝ) * exp (-b * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨K, hK, b, hb, hbound⟩ := uniform_rates hL hl hU hC hc hD hd
  refine ⟨K, hK, b, hb, ?_⟩
  intro n k hk hkn s h hr
  exact (hbound (hk.trans_le hkn) s h hr).2 hk hkn

/-- Under the classical equation and its quantitative bounds, no separate
relaxation hypothesis is needed. -/
theorem uniform_rates_of_classical (a : InitialBounds) (b : LandauBounds)
    (hl : 0 < l) (hU : 0 < U) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ K > (0 : ℝ), ∃ r > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ s : LocalizedFlow n,
      s.BoundedEntropyEstimates a.L₀ l U C c → ClassicalInputs a b s.f →
      sSup (s.fullEntropy '' Ici 0) ≤ K * exp (-r * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        sSup (s.marginalDistance hkn '' Ici 0) ≤
          K * √(k : ℝ) * exp (-r * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨D,hD,d,hd,hr⟩ := ClassicalInputs.relaxation a b
  obtain ⟨K,hK,r,hr',hbound⟩ := uniform_rates a.gaussian_pos hl hU hC hc hD.le hd
  refine ⟨K,hK,r,hr',?_⟩
  intro n hn s h hf
  exact hbound hn s h (hr s.f hf)

end FengWangKac.LocalizedFlow.BoundedEntropyEstimates
