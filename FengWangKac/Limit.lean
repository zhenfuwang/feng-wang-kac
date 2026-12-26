import FengWangKac.RenyiFlow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform convergence of normalized entropy

The time interval is the whole nonnegative half-line. The same constants
in the input estimates must work for all sufficiently large particle counts.
-/

noncomputable section
open MeasureTheory Real Set Filter Topology

namespace FengWangKac

theorem uniformRate_tendsto_zero (K : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => K * exp (-d * (log n) ^ (1 / 5 : ℝ))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (log n) ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hdecay := tendsto_exp_atBot.comp (h.const_mul_atTop_of_neg (neg_lt_zero.mpr hd))
  simpa only [mul_zero, Function.comp_def] using hdecay.const_mul K

namespace LocalizedFlow

variable {N : ℕ} {L l U C c : ℝ}

theorem fullEntropy_nonneg (s : LocalizedFlow N) (h : s.Estimates L l U C c)
    (hN : 0 < N) (hl : 0 < l) (hU : 0 < U) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ s.fullEntropy t :=
  (h.entropyPair hN hl hU t ht).entropy_nonneg

/-- Conditional entropic chaos, quantified uniformly over all nonnegative times. -/
theorem uniformEntropyLimit (u : ∀ n, LocalizedFlow n)
    {D d : ℝ} (hL : 0 < L) (hl : 0 < l) (hU : 0 < U)
    (hC : 0 ≤ C) (hc : 0 < c) (hD : 0 ≤ D) (hd : 0 < d)
    (h : ∀ᶠ n in atTop, (u n).Estimates L l U C c)
    (hrelax : ∀ᶠ n in atTop,
      EquilibriumRelaxation D d (fun t => velocityEntropy ((u n).f t) maxwellian)) :
    TendstoUniformlyOn (fun n => (u n).fullEntropy) (fun _ => 0) atTop (Ici 0) := by
  obtain ⟨K, _, b, hb, hbound⟩ := uniformTimePointwise hL hl hU hC hc hD hd
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, h, hrelax,
    (uniformRate_tendsto_zero K hb).eventually_lt_const hε] with n hn hs hr hsmall
  intro t ht
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ((u n).fullEntropy_nonneg hs hn hl hU ht)]
  exact lt_of_le_of_lt (hbound hn (u n) hs hr t ht) hsmall

end LocalizedFlow
end FengWangKac
