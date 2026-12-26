import FengWangKac.EntropyCeiling
import FengWangKac.RenyiFlow

/-!
# The two entropy estimates and their marginal consequences

The conditional estimates are stated for every positive particle count,
including the case of one particle. All constants are independent of the
marginal order, particle count and observation time.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.LocalizedFlow

variable {L l U C c D d : ℝ} {N k : ℕ} {s : LocalizedFlow N}

/-- The L¹ discrepancy of the k-coordinate marginal with respect to product volume. -/
def marginalDistance (s : LocalizedFlow N) (hkN : k ≤ N) (t : ℝ) :=
  ∫ x, |marginalDensity hkN (s.F t) x - tensorDensity (s.f t) x|

def allCountConstant (L l U C c : ℝ) := max (rateConstant L l U C c) (entropyCeiling l U)

theorem allCountConstant_pos (L : ℝ) (hl : 0 < l) (hU : 0 < U) (C c : ℝ) :
    0 < allCountConstant L l U C c :=
  (entropyCeiling_pos hl hU).trans_le (le_max_right _ _)

theorem Estimates.ceiling (h : s.Estimates L l U C c) (hN : 0 < N)
    (hl : 0 < l) (hU : 0 < U) (t : ℝ) (ht : 0 ≤ t) :
    s.fullEntropy t ≤ entropyCeiling l U := by
  have hc := h.contract 0 t le_rfl ht
  rw [h.product_initial] at hc
  exact normalizedEntropy_le_ceiling hN hl hU (h.profile 0 le_rfl) (h.profile t ht)
    (h.kac.nonneg t ht) (h.kac.mass t ht) hc

/-- The reduction of Theorem 1.3 now covers N = 1. -/
theorem finiteTimeAll (hN : 0 < N) (hL : 0 < L) (hl : 0 < l) (hU : 0 < U)
    (hC : 0 ≤ C) (hc : 0 < c) (h : s.Estimates L l U C c) (t : ℝ) (ht : 0 ≤ t) :
    s.fullEntropy t ≤ allCountConstant L l U C c / N *
      exp (allCountConstant L l U C c * t * √(log N)) :=
  finiteTime_of_entropyCeiling hN (rateConstant_pos hL l hU C c).le ht (h.ceiling hN hl hU t ht)
    (fun hn => s.finiteTime hn hL hl hU hC hc h t ht)

theorem Estimates.marginal (h : s.Estimates L l U C c) (hl : 0 < l) (hU : 0 < U)
    (hk : 0 < k) (hkN : k ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    s.marginalDistance hkN t ≤ √(4 * k * s.fullEntropy t) :=
  (h.exchangeable t ht).marginal_pinsker (h.entropyPair (hk.trans_le hkN) hl hU t ht)
    (h.profile t ht).toPositiveDensity hk hkN

/-- Corollary 1.4, with the same assumptions as the full entropy estimate. -/
theorem finiteTimeMarginal (hk : 0 < k) (hkN : k ≤ N)
    (hL : 0 < L) (hl : 0 < l) (hU : 0 < U) (hC : 0 ≤ C) (hc : 0 < c)
    (h : s.Estimates L l U C c) (t : ℝ) (ht : 0 ≤ t) :
    s.marginalDistance hkN t ≤ 2 * √(allCountConstant L l U C c) * √((k : ℝ) / N) *
      exp (allCountConstant L l U C c * t * √(log N) / 2) :=
  finiteTimeMarginalBound (allCountConstant_pos L hl hU C c).le
    (finiteTimeAll (hk.trans_le hkN) hL hl hU hC hc h t ht) (h.marginal hl hU hk hkN t ht)

/-- Uniform marginal conclusion of Theorem 1.5. -/
theorem uniformTimeMarginal (hL : 0 < L) (hl : 0 < l) (hU : 0 < U)
    (hC : 0 ≤ C) (hc : 0 < c) (hD : 0 ≤ D) (hd : 0 < d) :
    ∃ K > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {n k : ℕ}, 0 < k → ∀ hkN : k ≤ n,
      ∀ u : LocalizedFlow n, u.Estimates L l U C c →
      EquilibriumRelaxation D d (fun t => velocityEntropy (u.f t) maxwellian) →
      sSup (u.marginalDistance hkN '' Ici 0) ≤
        K * √(k : ℝ) * exp (-b * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨K, hK, b, hb, hbound⟩ := uniformTimePointwise hL hl hU hC hc hD hd
  refine ⟨2 * √K, by positivity, b / 2, by positivity, ?_⟩
  intro n k hk hkN u h hr
  apply csSup_le ((nonempty_Ici (a := (0 : ℝ))).image _)
  rintro _ ⟨t, ht, rfl⟩
  have h1 := hbound (hk.trans_le hkN) u h hr t ht
  apply (marginalRateOfEntropyBound hK.le h1 (h.marginal hl hU hk hkN t ht)).trans_eq
  congr 2
  ring

end FengWangKac.LocalizedFlow
