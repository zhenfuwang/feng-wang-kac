import FengWangKac.MarginalRates

/-!
# Finite-time estimates after direct cancellation in the low-energy inequality

The particle assumptions enter through a bound for the integrated entropy.
No score of the localized solution is required. The velocity cutoff is fixed
before applying Gronwall, so the inequality at each radius can come from
a separate approximation. The Gaussian tail of the discarded branch and
the finite-particle error are both absorbed into the initial shift.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.LocalizedFlow

variable {N k : ℕ} {L l U C c : ℝ} {s : LocalizedFlow N}

/-- Inputs after the localized dissipation has been canceled in the
regularized entropy inequality and the regularizer removed. -/
structure BoundedEntropyEstimates (s : LocalizedFlow N) (L l U C c : ℝ) : Prop
    extends s.Core L l U where
  low : ∀ R : ℝ, 0 < R → ∀ T, 0 ≤ T →
    IntervalIntegrable (s.lowEntropy L) volume 0 T ∧
    s.lowEntropy L T ≤ s.lowEntropy L 0 + ∫ t in (0 : ℝ)..T,
      C * R * (s.lowEntropy L t + 1 / N) + C * exp (-c * R ^ 2)

/-- The estimate on the full law from the two branches uses only the
initial localization and the entropy contraction of the high branch. -/
theorem Core.fullEntropy_le_low (h : s.Core L l U)
    (hN : 0 < N) (hL : 0 < L) (hl : 0 < l) (hU : 0 < U) (t : ℝ) (ht : 0 ≤ t) :
    s.fullEntropy t ≤ s.lowEntropy L t + highEnergyConstant L l U * exp (-2 * (N : ℝ)) := by
  have hpair := h.entropyPair hN hl hU t ht
  have h₀ := h.profile 0 le_rfl
  have hm : (∫ V, s.reference 0 V) = 1 := tensorDensity_mass_one h₀.mass
  have hp : 0 < s.retained L := cutoffMass_pos_of_gaussian hN hL
    (fun v => (h₀.pos v).le) h₀.mass h.gaussian
  have hq : 0 < 1 - s.retained L := discardedMass_pos hN (tensorDensity_pos h₀.pos) hm L
  have hmass : (∫ V, energyCutoff (smoothCutoff L) V * s.F t V) = s.retained L :=
    (h.energy_law t ht).cutoffMass_eq
      (Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero))
      (smoothCutoff_measurable L) (smoothCutoff_range L)
  have hχ : ∀ᵐ V : Configuration N ∂volume, energyCutoff (smoothCutoff L) V ∈ Icc (0 : ℝ) 1 :=
    ae_of_all _ fun V => (smoothCutoff_range L) _
      (div_nonneg ((Nat.cast_nonneg _).trans (energy_ge_count V)) (Nat.cast_nonneg _))
  have hhi : Integrable (entropyDensity (s.high L t) (s.reference t)) := by
    have hχm := (energyCutoff_smooth (N := N) L).continuous.measurable
    refine integrable_entropyDensity_localized hq (measurable_const.sub hχm) ?_
      (h.kac.integrable ht) hpair.pos hpair.integrable
    filter_upwards [hχ] with V hv
    exact ⟨sub_nonneg.mpr hv.2, sub_le_self _ hv.1⟩
  exact normalizedEntropy_branch_transfer hp hq (by ring) hχ hpair.nonneg hpair.pos
    hmass hpair.reference_mass hpair.integrable (h.lowPair hN hL hl hU t ht).integrable hhi
    (h.high_bound hN hL hl hU t ht)

/-- A uniform ceiling handles the one-particle case, where the velocity
cutoff used in the finite-time argument would have radius zero. -/
theorem Core.ceiling (h : s.Core L l U) (hN : 0 < N)
    (hl : 0 < l) (hU : 0 < U) (t : ℝ) (ht : 0 ≤ t) :
    s.fullEntropy t ≤ entropyCeiling l U := by
  have hc := h.contract 0 t le_rfl ht
  rw [h.product_initial] at hc
  exact normalizedEntropy_le_ceiling hN hl hU (h.profile 0 le_rfl) (h.profile t ht)
    (h.kac.nonneg t ht) (h.kac.mass t ht) hc

theorem Core.marginal (h : s.Core L l U) (hl : 0 < l) (hU : 0 < U)
    (hk : 0 < k) (hkN : k ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    s.marginalDistance hkN t ≤ √(4 * k * s.fullEntropy t) :=
  (h.exchangeable t ht).marginal_pinsker (h.entropyPair (hk.trans_le hkN) hl hU t ht)
    (h.profile t ht).toPositiveDensity hk hkN

namespace BoundedEntropyEstimates

/-- Gronwall with a fixed velocity cutoff. The shift by `(1 + A / 2) / N`
covers the additive error and the high-energy tail simultaneously. -/
private theorem fixed_cutoff {T A : ℝ} {y : ℝ → ℝ}
    (hN : 2 ≤ N) (hT : 0 ≤ T) (hA : 2 ≤ A) (hC : 0 ≤ C) (hc : 0 < c)
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hinit : y 0 ≤ 2 / N * exp (-2 * (N : ℝ)))
    (hint : IntervalIntegrable y volume 0 T)
    (he : ∀ t ∈ Icc 0 T, y t ≤ y 0 + ∫ r in (0 : ℝ)..t,
      C * velocityCutoff c N * (y r + 1 / N) + C * exp (-c * velocityCutoff c N ^ 2)) :
    y T + A * exp (-2 * (N : ℝ)) ≤ finiteTimeConstant A 2 C c / N *
      exp (finiteTimeConstant A 2 C c * T * √(log N)) := by
  let S := (1 + A / 2) / N
  let B := finiteTimeConstant A 2 C c
  let R := velocityCutoff c N
  have hn : (0 : ℝ) < N := by exact_mod_cast zero_lt_two.trans_le hN
  have ha := zero_le_two.trans hA
  have hR : 0 < R := velocityCutoff_pos hc hN
  have hB : 0 < B := finiteTimeConstant_pos ha zero_lt_two C c
  have hS : 1 / (N : ℝ) ≤ S := div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (half_pos (zero_lt_two.trans_le hA)).le) hn.le
  have htail : A * exp (-2 * (N : ℝ)) ≤ S := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv]
    calc
      _ ≤ A / (2 * N) := div_le_div_of_nonneg_left ha (by positivity)
        (by linarith only [add_one_le_exp (2 * N)])
      _ ≤ S := by
        rw [← div_div]
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hn.le
  have h0 : y 0 + S ≤ B / N := by
    have h₀ : y 0 ≤ 2 / N := hinit.trans
      (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith)))
    unfold S B finiteTimeConstant
    refine (add_le_add h₀ le_rfl).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((by linarith : 2 + (1 + A / 2) ≤ A + 1 + A / 2).trans
      (le_max_left _ _)) hn.le
  have hgr : C * R + C ≤ B * √(log N) :=
    (velocityCutoff_growth hc hC hN).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))
  let g (t : ℝ) := C * R * (y t + 1 / N) + C * exp (-c * R ^ 2)
  have hg : IntervalIntegrable g volume 0 T :=
    ((hint.add intervalIntegrable_const).const_mul _).add intervalIntegrable_const
  have hy (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ y t + S :=
    add_nonneg (hpos t ht) (le_trans (by positivity) hS)
  calc
    _ ≤ y T + S := add_le_add le_rfl htail
    _ ≤ (y 0 + S) * exp (B * √(log N) * T) := by
      refine integral_gronwall (y := fun t => y t + S) hT (by positivity) hg hy ?_ ?_
      · intro t ht
        exact (add_le_add (he t ht) le_rfl).trans_eq (add_right_comm _ _ _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hmem := Ioc_subset_Icc_self ht
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hgr (hy t hmem))
        unfold g R
        rw [velocityCutoff_tail hc hN]
        exact (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hS) (by positivity))
          (mul_le_mul_of_nonneg_left (hS.trans (le_add_of_nonneg_left (hpos t hmem))) hC)).trans_eq
            (add_mul _ _ _).symm
    _ ≤ _ := by
      rw [mul_right_comm B _ T]
      exact mul_le_mul_of_nonneg_right h0 (exp_pos _).le

theorem finiteTime (hN : 2 ≤ N) (hL : 0 < L) (hl : 0 < l) (hU : 0 < U)
    (hC : 0 ≤ C) (hc : 0 < c) (h : s.BoundedEntropyEstimates L l U C c)
    (T : ℝ) (hT : 0 ≤ T) :
    s.fullEntropy T ≤ rateConstant L l U C c / N *
      exp (rateConstant L l U C c * T * √(log N)) := by
  have hn := zero_lt_two.trans_le hN
  have hR := velocityCutoff_pos hc hN
  have he := h.low _ hR
  refine (h.fullEntropy_le_low hn hL hl hU T hT).trans
    (fixed_cutoff hN hT (two_le_highEnergyConstant hL l hU.le) hC hc
      (fun t ht => (h.lowPair hn hL hl hU t ht.1).entropy_nonneg)
      ?_ (he T hT).1 (fun t ht => (he t ht.1).2))
  unfold lowEntropy LocalizedFlow.low
  rw [h.product_initial]
  exact normalizedEntropy_localized_of_gaussian hn hL (h.profile 0 le_rfl).pos
    (h.profile 0 le_rfl).mass h.gaussian (smoothCutoff_measurable L)
    (smoothCutoff_range L) (smoothCutoff_one L)

/-- Theorem 1.3 for every positive particle count. -/
theorem finiteTimeAll (hN : 0 < N) (hL : 0 < L) (hl : 0 < l) (hU : 0 < U)
    (hC : 0 ≤ C) (hc : 0 < c) (h : s.BoundedEntropyEstimates L l U C c)
    (t : ℝ) (ht : 0 ≤ t) :
    s.fullEntropy t ≤ allCountConstant L l U C c / N *
      exp (allCountConstant L l U C c * t * √(log N)) :=
  finiteTime_of_entropyCeiling hN (rateConstant_pos hL l hU C c).le ht (h.ceiling hN hl hU t ht)
    (fun hn => finiteTime hn hL hl hU hC hc h t ht)

/-- Corollary 1.4 using the same constant as the entropy estimate. -/
theorem finiteTimeMarginal (hk : 0 < k) (hkN : k ≤ N)
    (hL : 0 < L) (hl : 0 < l) (hU : 0 < U) (hC : 0 ≤ C) (hc : 0 < c)
    (h : s.BoundedEntropyEstimates L l U C c) (t : ℝ) (ht : 0 ≤ t) :
    s.marginalDistance hkN t ≤ 2 * √(allCountConstant L l U C c) * √((k : ℝ) / N) *
      exp (allCountConstant L l U C c * t * √(log N) / 2) :=
  finiteTimeMarginalBound (allCountConstant_pos L hl hU C c).le
    (finiteTimeAll (hk.trans_le hkN) hL hl hU hC hc h t ht) (h.marginal hl hU hk hkN t ht)

end BoundedEntropyEstimates
end FengWangKac.LocalizedFlow
