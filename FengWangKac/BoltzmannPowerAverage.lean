import FengWangKac.BoltzmannAffineAverage
import FengWangKac.BoltzmannRootGap
import FengWangKac.BoltzmannProfileCost

/-! # Averaging fractional powers of conditional mutual information -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin m} {W : Rate} {e : Fin j ⊕ Fin m ≃ Fin n} {L : ℝ}
variable {A B C D s u : ℝ}

open scoped Topology

def tangentSlope (s t : ℝ) := t ^ s * s / t

theorem tangent_power {t x : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    x ^ s ≤ tangentSlope s t * x + (1-s) * t ^ s := by
  have hh := mul_le_mul_of_nonneg_left (weighted_power (div_nonneg hx ht.le) hs hs')
    (Real.rpow_nonneg ht.le s)
  rw [← Real.mul_rpow ht.le (div_nonneg hx ht.le),mul_div_cancel₀ _ ht.ne'] at hh
  refine hh.trans_eq ?_
  unfold tangentSlope
  ring

theorem tangent_at {t : ℝ} (s : ℝ) (ht : 0 < t) :
    tangentSlope s t * t + (1-s) * t ^ s = t ^ s := by
  rw [tangentSlope,div_mul_cancel₀ _ ht.ne']
  ring

def PowerTrial (W : Rate) (f : Velocity → ℝ) (A B C D s : ℝ) : Prop :=
  ∀ {r : ℕ} (hr : 2 ≤ r) (Q : Configuration r → ℝ), ExchangeableDensity Q →
    EntropyPair Q (tensorDensity f) → TrialTerms W Q f hr →
    trial W f r Q ≤ A * blockD Q f 1 + B * blockD Q f 2 +
      C * √(pairExcess Q f) + D * pairExcess Q f ^ s

theorem PowerTrial.tangent (hp : PowerTrial W f A B C D s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hs : 0 < s) (hs' : s ≤ 1) (hf : PositiveDensity f) {t : ℝ} (ht : 0 < t) :
    AffineTrial W f A B (C * tangentSlope (1/2) t + D * tangentSlope s t)
      (C * ((1-1/2) * t ^ (1/2:ℝ)) + D * ((1-s)*t ^ s)) := by
  intro r hr Q he hQ hq
  obtain ⟨a,b,h⟩ := profile_exists he hQ hf hr
  have hh := tangent_power h.info_nonneg ht (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hk := tangent_power h.info_nonneg ht hs.le hs'
  apply (hp hr Q he hQ hq).trans
  rw [Real.sqrt_eq_rpow]
  linarith only [mul_le_mul_of_nonneg_left hh hC,mul_le_mul_of_nonneg_left hk hD]

theorem LogProduction.power {k : Fin n} (hg : LogProduction W F f k)
    (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hn : 2 ≤ n) (hp : PowerTrial W f A B C D s)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hs : 0 < s) (hs' : s ≤ 1) :
    let H := normalizedEntropy F (tensorDensity f)
    2 * production W F f k ≤ A * (2*H) + B * (4*H) + C * √(6*H/n) + D * (6*H/n) ^ s := by
  intro H
  let I := 6*H/n
  have hH : 0 ≤ H := (convex_blocks he hF hf hn).nonneg
  have hI : 0 ≤ I := by unfold I; positivity
  let G := fun t : ℝ => A * (2*H) + B * (4*H) + C * √t + D * t ^ s
  have hc : Continuous G := by
    have h : Continuous (fun t : ℝ => t ^ s) :=
      continuous_id.rpow_const (fun _ => Or.inr hs.le)
    exact ((continuous_const.add (continuous_const.mul continuous_id.sqrt)).add
      (continuous_const.mul h))
  apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] I ≤ 𝓝 I))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hh : I < t := ht
  have ht' := hI.trans_lt hh
  have hv : 0 ≤ C * tangentSlope (1/2) t + D * tangentSlope s t := by
    unfold tangentSlope
    positivity
  have hx := hg.affine he hF hf hn (hp.tangent hC hD hs hs' hf ht') hA hB hv
  refine hx.trans ?_
  change _ + _ * I + _ ≤ A * (2*H) + B * (4*H) + C * √t + D * t ^ s
  rw [Real.sqrt_eq_rpow]
  linarith only [mul_le_mul_of_nonneg_left hh.le hv,
    congrArg (C * ·) (tangent_at (1/2) ht'),congrArg (D * ·) (tangent_at s ht')]

end FengWangKac.Boltzmann
