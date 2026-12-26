import FengWangKac.MarginalLimits
import FengWangKac.EmpiricalVariance

/-!
# Uniform empirical convergence for the original particle solutions

For tests bounded in absolute value by one, a repeated label costs
at most 2/N. Distinct labels are controlled by the first two marginal
estimates. All bounds are uniform on the nonnegative time half-line.
-/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology

namespace FengWangKac

variable {F : ∀ n, ℝ → Configuration n → ℝ} {f : ℝ → Velocity → ℝ} {K D d : ℝ}
  {φ : Velocity → ℝ} {ε : ℝ}

def deviationProbability (F : ∀ n, ℝ → Configuration n → ℝ) (f : ℝ → Velocity → ℝ)
    (φ : Velocity → ℝ) (ε : ℝ) (n : ℕ) (t : ℝ) :=
  ∫ V in {V : Configuration n | ε ≤ |empiricalAverage φ V - ∫ v, φ v * f t v|}, F n t V

theorem OriginalRates.deviation {n : ℕ} (hr : OriginalRates K D d f (F n))
    (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) (hf : PositiveDensity (f t))
    (hx : ExchangeableDensity (F n t)) (hc : Continuous φ) (hb : ∀ v, |φ v| ≤ 1)
    (hε : 0 < ε) :
    deviationProbability F f φ ε n t ≤
      (2 / n + (D * √2 + 2 * D) * exp (-d * (log n) ^ (1 / 5 : ℝ))) / ε ^ 2 := by
  have hp := hr.entropy_pair t ht
  let a := ∫ v, φ v * f t v
  have htest (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
      |(∫ W, tensorTest (fun _ : Fin k => φ) W * marginalDensity hkn (F n t) W) - a ^ k| ≤
        D * √(k : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
    have hm := hp.marginal hf hkn
    have h := bounded_observation hm.integrable_left hm.integrable_right
      (continuous_tensorTest (φ := fun _ : Fin k => φ) (fun _ => hc)).measurable
      (B := 1) (fun V => by rw [Real.norm_eq_abs]; exact abs_tensorTest_le (fun _ => hb) V)
    rw [integral_tensorTest, Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul] at h
    exact h.trans ((hr.pointwise t ht).2 hk hkn)
  refine (Empirical.probability_le hp.nonneg hp.integrable_left hc hb a hε).trans ?_
  refine div_le_div_of_nonneg_right ((Empirical.variance_le hx hp.nonneg hp.mass hn hc hb
    (Empirical.abs_target_le hf hb)).trans ?_) (sq_nonneg _)
  have h₁ := htest 1 (by decide) (by omega)
  have h₂ := htest 2 (by decide) hn
  rw [pow_one, Nat.cast_one, sqrt_one,mul_one] at h₁
  rw [Nat.cast_ofNat] at h₂
  rw [add_mul, mul_assoc (2 : ℝ) D, ← add_assoc]
  exact add_le_add (add_le_add le_rfl h₂) (mul_le_mul_of_nonneg_left h₁ (by norm_num))

theorem OriginalRates.empirical_uniform (hr : ∀ n, 0 < n → OriginalRates K D d f (F n))
    (hd : 0 < d) (hf : ∀ t, 0 ≤ t → PositiveDensity (f t))
    (hx : ∀ n, 0 < n → ∀ t, 0 ≤ t → ExchangeableDensity (F n t))
    (hc : Continuous φ) (hb : ∀ v, |φ v| ≤ 1) (hε : 0 < ε) :
    TendstoUniformlyOn (deviationProbability F f φ ε) (fun _ => 0) atTop (Ici 0) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).add
    (uniformRate_tendsto_zero (D * √2 + 2 * D) hd)).div_const (ε^2)
  rw [zero_add,zero_div] at h
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [eventually_ge_atTop 2,h.eventually_lt_const hδ] with n hn hsmall
  intro t ht
  have hn' : 0 < n := by omega
  have hp : 0 ≤ deviationProbability F f φ ε n t :=
    Empirical.probability_nonneg ((hr n hn').entropy_pair t ht).nonneg _
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hp]
  exact lt_of_le_of_lt ((hr n hn').deviation hn ht (hf t ht) (hx n hn' t ht) hc hb hε) hsmall

end FengWangKac
