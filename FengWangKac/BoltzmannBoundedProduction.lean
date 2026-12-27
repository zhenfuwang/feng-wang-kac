import FengWangKac.BoltzmannGaussianGain
import FengWangKac.BoltzmannPenalty

/-! # Production bound for a uniform finite collision frequency -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}

def productionConstant (c C a A s : ℝ) :=
  2*s⁻¹ + 8 + 3*s⁻¹ * gaussianGainFactor c C a A s

theorem productionConstant_pos (c C a A : ℝ) (hs : 0 < s) :
    0 < productionConstant c C a A s := by
  have hh := gaussianGainFactor_nonneg c C a A s
  unfold productionConstant
  positivity

theorem absorb_gain {H N B : ℝ} (hH : 0 ≤ H) (hn : 1 ≤ N) (hL : 0 ≤ L)
    (hB : 0 ≤ B) (hs : 0 < s) (hs' : 2*s ≤ 1) :
    (2*s⁻¹+2)*L*H + L*√(6*H/N) + s⁻¹/2 * (L*B) * (6*H/N)^s ≤
      (2*s⁻¹+8+3*s⁻¹*B)*L*(H + N ^ (-kappa s)) := by
  have hi : H ≤ H + N ^ (-kappa s) := le_add_of_nonneg_right
    (Real.rpow_nonneg (zero_le_one.trans hn) _)
  have ht := information_power hs (by linarith) hH (zero_lt_one.trans_le hn)
  have hu := information_sqrt hs hs' hH hn
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hi (show 0 ≤ (2*s⁻¹+2)*L by positivity))
    (mul_le_mul_of_nonneg_left hu hL))
    (mul_le_mul_of_nonneg_left ht (show 0 ≤ s⁻¹/2*(L*B) by positivity))).trans_eq ?_
  ring

theorem LogProduction.bounded {k : Fin n} (hg : LogProduction W F f k)
    (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (h : TwoGaussians f c C a A)
    (hn : 2 ≤ n) (hb : W.pair.Bounded L) (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a/A) :
    production W F f k ≤ productionConstant c C a A s * L *
      (normalizedEntropy F (tensorDensity f) + (n:ℝ) ^ (-kappa s)) := by
  have hd := h.gain_estimate hf hb hs (by linarith) ((lt_div_iff₀ h.exponent).mp ha)
  exact (hg.fractional he hF hn hb hs hs' hd).trans
    (absorb_gain (convex_blocks he hF hf hn).nonneg
      (by exact_mod_cast (show 1 ≤ n by omega)) hb.nonneg
      (gaussianGainFactor_nonneg c C a A s) hs hs')

theorem bounded_production {k : Fin n} (he : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (h : TwoGaussians f c C a A) (hn : 2 ≤ n) (hb : W.pair.Bounded L)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a/A)
    (hi : FiniteProduction W F f k) :
    production W F f k ≤ productionConstant c C a A s * L *
      (normalizedEntropy F (tensorDensity f) + (n:ℝ) ^ (-kappa s)) :=
  hi.log_production.bounded he hF hf h hn hb hs hs' ha

end FengWangKac.Boltzmann
