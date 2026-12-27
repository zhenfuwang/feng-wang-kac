import FengWangKac.BoltzmannFractionalProduction
import FengWangKac.BoltzmannGaussian

/-! # Comparing the gain with two Gaussian envelopes -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}

structure TwoGaussians (f : Velocity → ℝ) (c C a A : ℝ) : Prop where
  lower_pos : 0 < c
  upper_pos : 0 < C
  decay : 0 < a
  exponent : 0 < A
  lower : ∀ v, bell c A v ≤ f v
  upper : ∀ v, f v ≤ bell C a v

def pairBell (a : ℝ) (p : Pair) := exp (-a * energy p)

theorem pairBell_integrable (ha : 0 < a) : Integrable (pairBell a) := by
  have h := (gaussian_integrable_velocity ha).mul_prod (gaussian_integrable_velocity ha)
  apply h.congr
  filter_upwards with p
  rw [pairBell,energy,mul_add,Real.exp_add]

theorem bell_product (C a : ℝ) (p : Pair) :
    product (bell C a) (bell C a) p = C^2 * pairBell a p := by
  rw [product,bell,bell,pairBell,energy,mul_add,Real.exp_add]
  ring

namespace TwoGaussians

theorem pos (h : TwoGaussians f c C a A) (v : Velocity) : 0 < f v :=
  (mul_pos h.lower_pos (exp_pos _)).trans_le (h.lower v)

theorem pair_lower (h : TwoGaussians f c C a A) (p : Pair) :
    c^2 * pairBell A p ≤ product f f p := by
  rw [← bell_product]
  exact mul_le_mul (h.lower _) (h.lower _)
    (mul_nonneg h.lower_pos.le (exp_pos _).le) (h.pos _).le

theorem pair_upper (h : TwoGaussians f c C a A) (p : Pair) :
    product f f p ≤ C^2 * pairBell a p := by
  rw [← bell_product]
  exact mul_le_mul (h.upper _) (h.upper _) (h.pos _).le
    (mul_nonneg h.upper_pos.le (exp_pos _).le)

theorem outgoing_upper (h : TwoGaussians f c C a A) (z : Event) :
    outgoingMass f z ≤ C^2 * pairBell a (before z) := by
  simpa only [after,pairBell,energy_outgoing] using h.pair_upper (after z)

theorem gain (h : TwoGaussians f c C a A) (hb : W.pair.Bounded L) (p : Pair) :
    averagedGain W f p ≤ L * (C^2 * pairBell a p) := by
  have hp : 0 ≤ C^2 * pairBell a p := mul_nonneg (sq_nonneg _) (exp_pos _).le
  refine (le_abs_self _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hb.bound p) hp))
  rw [← Real.norm_eq_abs,Jump.frequency,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hb.integrable p).mul_const _)
  filter_upwards with σ
  have he : 0 ≤ outgoingMass f (p,σ) := mul_nonneg (h.pos _).le (h.pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg (W.nonneg _) he)]
  exact mul_le_mul_of_nonneg_left (h.outgoing_upper (p,σ)) (W.nonneg _)

theorem gain_ratio_power (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hb : W.pair.Bounded L) (hs : 0 < s) (p : Pair) :
    averagedGain W f p / (product f f p)^s ≤
      L * (C^2/(c^2)^s) * pairBell (a-s*A) p := by
  have hc := h.lower_pos
  have hl := hb.nonneg
  have hh : 0 < pairBell A p := exp_pos _
  have hp : 0 ≤ L * (C^2 * pairBell a p) :=
    (averagedGain_nonneg W hf p).trans (h.gain hb p)
  refine (div_le_div₀ hp (h.gain hb p) (by positivity)
    (Real.rpow_le_rpow (by positivity) (h.pair_lower p) hs.le)).trans_eq ?_
  rw [Real.mul_rpow (sq_nonneg _) hh.le]
  have he : pairBell (a-s*A) p = pairBell a p / (pairBell A p)^s := by
    simp only [pairBell,← Real.exp_mul,← Real.exp_sub]
    congr 1
    ring
  rw [he]
  ring

end TwoGaussians
end FengWangKac.Boltzmann
