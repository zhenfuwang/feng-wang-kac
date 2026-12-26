import FengWangKac.DirectDissipation

/-!
# Theorem 1.5 with explicit analytical hypotheses

The same hypotheses give both rates. The one-particle relaxation
estimate follows from the entropy identity and continuum coercivity.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.LocalizedFlow

theorem uniform_rates (a : InitialBounds) (b : LandauBounds) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n →
      ∀ u : LocalizedFlow n, u.FlowInputs a b →
      sSup (u.fullEntropy '' Ici 0) ≤ K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup (u.marginalDistance hmn '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨l, hl, U, hU, C, hC, c, hc, h⟩ := estimates_of_inputs a b
  obtain ⟨D, hD, d, hd, hrelax⟩ := ClassicalInputs.relaxation a b
  obtain ⟨M, hM, r, hr, hf⟩ := uniformTime a.gaussian_pos hl hU hC.le hc hD.le hd
  obtain ⟨P, hP, s, hs, hm⟩ := uniformTimeMarginal a.gaussian_pos hl hU hC.le hc hD.le hd
  refine ⟨max M P, hM.trans_le (le_max_left _ _), min r s, lt_min hr hs, ?_⟩
  intro n hn u hu
  have he := h hn u hu
  have ht := hrelax u.f hu.landau
  have hlog := log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast hn)
  constructor
  · apply (hf hn u he ht).trans
    gcongr
    · exact le_max_left _ _
    · exact min_le_left _ _
  · intro m hpos hmn
    apply (hm hpos hmn u he ht).trans
    gcongr
    · exact le_max_right _ _
    · exact min_le_right _ _

end FengWangKac.LocalizedFlow
