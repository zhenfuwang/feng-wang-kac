import FengWangKac.Reduction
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

variable {N : ℕ} {L A a C c : ℝ}

theorem fullEntropy_nonneg (s : LocalizedFlow N) (h : s.Estimates L A a C c)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ s.fullEntropy t := by
  have hm (r : ℝ) (hr : 0 ≤ r) : (∫ V, s.reference r V) = 1 :=
    tensorDensity_mass_one (h.mass r hr)
  have hi := Integrable.of_integral_ne_zero ((hm 0 le_rfl).trans_ne one_ne_zero)
  have hmass : (∫ V, s.F t V) = 1 := by
    have h₁ := ((h.energy_law t ht) (fun _ => 1) measurable_const (hi.const_mul 1)).2
    simpa only [one_mul, hm 0 le_rfl] using h₁
  exact normalizedEntropy_nonneg (h.nonneg t ht)
    (ae_of_all _ (tensorDensity_pos (h.positive t ht)))
    (Integrable.of_integral_ne_zero (hmass.trans_ne one_ne_zero))
    (Integrable.of_integral_ne_zero ((hm t ht).trans_ne one_ne_zero))
    (h.full_int t ht) hmass (hm t ht)

/-- Conditional entropic chaos, quantified uniformly over all nonnegative times. -/
theorem uniformEntropyLimit (u : ∀ n, LocalizedFlow n)
    {B b : ℝ} (hL : 0 < L) (hA : 2 ≤ A) (ha : a ∈ Ioc (0 : ℝ) 2)
    (hC : 0 ≤ C) (hc : 0 < c) (hB : 0 < B) (hb : 0 < b)
    (h : ∀ᶠ n in atTop, (u n).Estimates L A a C c)
    (hcomp : ∀ᶠ n in atTop, ∀ r t, 0 ≤ r → r ≤ t → (u n).fullEntropy t ≤
      B * (u n).fullEntropy r + B * exp (-b * r ^ (2 / 5 : ℝ))) :
    TendstoUniformlyOn (fun n => (u n).fullEntropy) (fun _ => 0) atTop (Ici 0) := by
  have hK := finiteTimeConstant_pos (by linarith : 0 ≤ A) ha.1 C c
  obtain ⟨K, _, d, hd, hbound⟩ := uniformTimeEntropyBound hK hB hb
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 2, h, hcomp,
    (uniformRate_tendsto_zero K hd).eventually_lt_const hε] with n hn hs hcompare hsmall
  intro t ht
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ((u n).fullEntropy_nonneg hs ht)]
  exact lt_of_le_of_lt (hbound (N := n) (by omega) (u n).fullEntropy
    ((u n).finiteTime hn hL hA ha hC hc hs) hcompare t ht) hsmall

end LocalizedFlow
end FengWangKac
