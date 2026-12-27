import FengWangKac.BoltzmannFractionalTrial
import FengWangKac.BoltzmannPowerAverage

/-! # Production with finite total frequency and a finite gain moment -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin n} {hf : PositiveDensity f} {a : Velocity → ℝ} {b : Pair → ℝ}
variable {W : Rate} {L C : ℝ}
variable {s D : ℝ}

theorem power_trial (hb : W.pair.Bounded L) (hs : 0 < s) (hs' : 2*s ≤ 1)
    (hd : GainEstimate W hf s D) :
    PowerTrial W f (4*L) (L * (s⁻¹-1)) (2*L) (s⁻¹ * D) s := by
  intro r hr Q he hQ hq
  refine (fractional_trial he hQ hf hb hq hs hs' hd).trans_eq ?_
  unfold trialBound incomingBound
  ring

theorem LogProduction.fractional {k : Fin n} (hg : LogProduction W F f k)
    (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hn : 2 ≤ n) (hb : W.pair.Bounded L)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (hd : GainEstimate W hf s D) :
    let H := normalizedEntropy F (tensorDensity f)
    production W F f k ≤
      (2*s⁻¹+2)*L*H + L*√(6*H/n) + s⁻¹/2 * D * (6*H/n) ^ s := by
  intro H
  have hL := hb.nonneg
  have hD := hd.nonneg
  have hi : 0 ≤ s⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ hs).mpr (by linarith))
  have hh := hg.power he hF hf hn (power_trial hb hs hs' hd)
    (by positivity) (mul_nonneg hL hi) (by positivity) (by positivity) hs (by linarith)
  dsimp only at hh
  unfold H
  linarith only [hh]

def squareGain (W : Rate) (f : Velocity → ℝ) (p : Pair) :=
  (averagedGain W f p / √(product f f p))^2

def gainNorm (W : Rate) (f : Velocity → ℝ) := √(∫ p, squareGain W f p)

theorem squareGain_eq (W : Rate) (hf : PositiveDensity f) (p : Pair) :
    product f f p * relativeGain W f p ^ (1-1/2:ℝ)⁻¹ = squareGain W f p := by
  have hp := product_pos hf p
  rw [show (1-1/2:ℝ)⁻¹ = 2 by norm_num,Real.rpow_two,relativeGain,squareGain,
    div_pow,div_pow,sq_sqrt hp.le]
  field_simp

theorem square_estimate (hf : PositiveDensity f) (hi : Integrable (squareGain W f)) :
    GainEstimate W hf (1/2) (gainNorm W f) := by
  constructor
  · rw [pairReference_integrable]
    simp only [squareGain_eq W hf]
    exact hi
  rw [gainMoment,pairReference_integral]
  simp only [squareGain_eq W hf]
  rw [gainNorm,sqrt_eq_rpow,show (1-1/2:ℝ) = 1/2 by norm_num]

theorem LogProduction.root {k : Fin n} (hg : LogProduction W F f k)
    (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hn : 2 ≤ n) (hb : W.pair.Bounded L) (hi : Integrable (squareGain W f)) :
    let H := normalizedEntropy F (tensorDensity f)
    production W F f k ≤ 6*L*H + (L + gainNorm W f)*√(6*H/n) := by
  intro H
  refine (hg.fractional he hF hn hb (by norm_num) (by norm_num) (square_estimate hf hi)).trans_eq ?_
  rw [← sqrt_eq_rpow]
  unfold H
  ring

end FengWangKac.Boltzmann
