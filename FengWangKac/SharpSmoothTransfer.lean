import FengWangKac.SharpSmoothPowerSwitch
import FengWangKac.SharpSmoothEntropyIntegral
import FengWangKac.SharpSmoothRenyi

/-!
# Comparing the first marginal before and after smoothing

The estimate uses two Rényi moments of the reference density, a
power moment of the original likelihood, and stability in the
weighted square norm. Each term is uniform over the time interval.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp

variable {N : ℕ} {F P : Configuration N → ℝ} {f g : Velocity → ℝ} {h p M A C : ℝ}

def firstEntropy (hn : 1 ≤ N) (F : Configuration N → ℝ) (f : Velocity → ℝ) :=
  totalEntropy (marginalDensity hn F) (tensorDensity f)

def logPenalty (p A C : ℝ) := 12 * (1 + cutoffSlope (transferPower p)) * A + C

def tailPenalty (p M C : ℝ) := 4 / (transferPower p - 1) * (M + exp C)

theorem transfer_first (hn : 1 ≤ N) (hp : 1 < p) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hF : EntropyPair F (tensorDensity f)) (hP : EntropyPair P (tensorDensity g))
    (hi : Integrable (powerDensity F (tensorDensity f) p))
    (hm : (∫ V, powerDensity F (tensorDensity f) p V) ≤ M)
    (hfg : Integrable (renyiIntegrand 1 f g) ∧ renyiDivergence 1 f g ≤ C * h^4)
    (hgf : Integrable (renyiIntegrand 1 g f) ∧ renyiDivergence 1 g f ≤ C * h^4)
    (hs : let D := fun x => marginalDensity hn F x - marginalDensity hn P x
          let S := fun x => marginalDensity hn P x + tensorDensity g x
          Integrable (fun x => D x ^ 2 / S x) ∧ (∫ x, D x ^ 2 / S x) ≤ A * h^4) :
    firstEntropy hn F f ≤ 100 * firstEntropy hn P g +
      logPenalty p A C * h^4 * (1 + log N) + tailPenalty p M C / (N:ℝ)^3 := by
  have hr := transferPower_gt hp
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hw := log_nonneg hN
  have hl := cutoffSlope_pos hr
  have ht : renyiMoment 1 f g ≤ exp C := by
    rw [← Real.log_le_iff_le_exp (zero_lt_one.trans_le (renyiMoment_one_le one_pos hf hg hfg.1))]
    have he := hfg.2
    rw [renyiDivergence,div_one] at he
    exact he.trans (mul_le_of_le_one_right hC (pow_le_one₀ hh hh'))
  have hx := (entropy_change_of_reference hn one_pos hf hg hfg.1 hF).1
  obtain ⟨iz,hz⟩ := power_switch hF hf hg hp hi hfg.1 hn
  have hz' := hz.trans (add_le_add hm ht)
  have h₁ := entropy_transfer_common (hx.marginal hg hn) (hP.marginal hg hn) hN hr iz hs.1
  have h₂ := (entropy_change_of_reference (N := 1) one_pos one_pos hg hf hgf.1
    (hx.marginal hg hn)).2
  norm_num at h₂
  have hb := mul_le_mul_of_nonneg_left hs.2
    (show 0 ≤ 6 * (1 + cutoffSlope (transferPower p) * log N) by positivity)
  have hd := sub_pos.mpr hr
  have hc := mul_le_mul_of_nonneg_left hz'
    (show 0 ≤ 2 / (transferPower p - 1) / (N:ℝ)^3 by positivity)
  have he : (1 + cutoffSlope (transferPower p)*log N) * (A*h^4) ≤
      (1 + cutoffSlope (transferPower p)) * A * h^4 * (1+log N) := by
    linarith only [mul_nonneg hl.le (mul_nonneg hA (by positivity : 0 ≤ h^4)),
      mul_nonneg hw (mul_nonneg hA (by positivity : 0 ≤ h^4))]
  unfold firstEntropy logPenalty tailPenalty
  rw [totalEntropy_eq one_pos]
  rw [totalEntropy_eq one_pos] at h₁
  norm_num only [Nat.cast_one,one_mul] at h₁ ⊢
  rw [show 4 / (transferPower p - 1) * (M + exp C) / (N:ℝ)^3 =
    2 * (2 / (transferPower p - 1) / (N:ℝ)^3 * (M + exp C)) by ring]
  dsimp only at hb
  linarith only [h₁,h₂,hgf.2,hb,hc,he,
    mul_nonneg (mul_nonneg hC (by positivity : 0 ≤ h^4)) hw]

end FengWangKac.Sharp
