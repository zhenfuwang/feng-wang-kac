import FengWangKac.SharpTailLower
import FengWangKac.SharpTailThreshold
import FengWangKac.SharpTailTilt
import FengWangKac.SharpTailEnvelope

/-!
# Simultaneous tail bounds for the sharp Landau comparison

Both exponents and the threshold are independent of the particle count.
The same tail estimate persists after normalization, at cost at most four.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L K B p : ℝ}

structure PowerTailBounds (P G : Configuration N → ℝ) (K B p p₀ : ℝ) : Prop where
  integrable : Integrable (powerDensity P G p)
  weighted : Integrable (fun V => (1 + energy V)^2 * powerDensity P G p V)
  tail : (∫ V in (lowEnergy K N)ᶜ, (1 + energy V)^2 * powerDensity P G p V) ≤
    exp (-2 * (N:ℝ))
  mass : 1 / 2 ≤ ∫ V in lowEnergy K N, P V
  lower : (2 : ℝ)^(-p₀) ≤ truncatedPower P G B p
  log_lower : -p₀ * log 2 ≤ log (truncatedPower P G B p)
  quarter : 1 / 4 ≤ truncatedPower P G B p

theorem power_tail_bounds (hl : 0 < l) (hL : 0 < L)
    (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hn : 0 < N) (hp : 1 ≤ p) (hq : p ≤ powerMax l L)
    (hK : powerThreshold l L ≤ K) (hB : K ≤ B) :
    PowerTailBounds P G K B p (powerMax l L) := by
  have hi := hP.power_integrable hG hl hL hn hp hq
  have hm := hP.mass_lower hl hL hn (hK.trans hB)
  have ha := hP.truncatedPower_lower hG hp hq hi.integrableOn hm
  refine ⟨hi,hP.weighted_integrable hG hl hL hn hp hq,hP.weighted_tail hG hl hL hn hp hq hK,
    hP.mass_lower hl hL hn hK,ha,hP.log_truncatedPower_lower hG hp hq hi.integrableOn hm,?_⟩
  refine le_trans ?_ ha
  have h : (1 : ℝ) / 4 = (2:ℝ)^(-(2:ℝ)) := by
    rw [Real.rpow_neg (by norm_num),Real.rpow_two]
    norm_num
  rw [h]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (powerMax_le_two l L))

theorem PowerTailBounds.pos {p₀ : ℝ} (ht : PowerTailBounds P G K B p p₀) :
    0 < truncatedPower P G B p := lt_of_lt_of_le (by norm_num) ht.quarter

theorem PowerTailBounds.tilt_tail {p₀ : ℝ} (ht : PowerTailBounds P G K B p p₀)
    (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G) :
    (∫ V in (lowEnergy K N)ᶜ, (1 + energy V)^2 * truncatedTilt P G B p V) ≤
      4 * exp (-2 * (N:ℝ)) := by
  have hi : Integrable (fun V => (1 + energy V)^2 * truncatedTilt P G B p V) := by
    refine ((ht.weighted.div_const (truncatedPower P G B p)).indicator
      (measurableSet_lowEnergy (K := B))).congr ?_
    filter_upwards with V
    by_cases hv : V ∈ lowEnergy B N
    · simp only [truncatedTilt,Set.indicator_of_mem hv,mul_div_assoc]
    simp [truncatedTilt,hv]
  have ht' := ht.weighted.const_mul 4
  refine le_trans (integral_mono_ae hi.integrableOn ht'.integrableOn ?_) ?_
  · filter_upwards [ae_restrict_of_ae (hP.power_pos hG p)] with V hv
    by_cases hx : V ∈ lowEnergy B N
    · rw [truncatedTilt,Set.indicator_of_mem hx,← mul_div_assoc,div_le_iff₀ ht.pos]
      have hq : 1 ≤ 4 * truncatedPower P G B p := by linarith only [ht.quarter]
      exact (le_mul_of_one_le_left (by positivity) hq).trans_eq (by ring)
    simp only [truncatedTilt,Set.indicator_of_notMem hx,mul_zero]
    positivity
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ht.tail (by norm_num)

/-- A common profile for the initial density and the reference at the
observation time fixes the power and energy windows before choosing N. -/
theorem solution_tail_bounds (hl : 0 < l) (hL : 0 < L) :
    ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ ≤ 2 ∧ ∃ K₀ > (0 : ℝ),
      ∀ {n : ℕ}, 0 < n → ∀ (g f : Velocity → ℝ) (F : ℝ → Configuration n → ℝ),
        GaussianProfile l L g → Continuous g → GaussianProfile l L f → Continuous f →
        IsWeakKacSolution F → F 0 =ᵐ[volume] tensorDensity g → ∀ t, 0 ≤ t →
        ∀ p, 1 ≤ p → p ≤ p₀ → ∀ K, K₀ ≤ K → ∀ B, K ≤ B →
          PowerTailBounds (F t) (tensorDensity f) K B p p₀ := by
  have ha := lt_min hl zero_lt_one
  have hb := zero_lt_one.trans (envelopeCost_gt_one l hL)
  refine ⟨_,powerMax_gt_one ha hb,powerMax_le_two _ _,_,powerThreshold_pos ha (envelopeCost l L),?_⟩
  intro n hn g f F hg hgc hf hfc hF hi t ht p hp hq K hK B hB
  exact power_tail_bounds ha hb (solution_envelope hl hL hg hgc hn hF hi ht)
    (product_envelope hl hL hf hfc n) hn hp hq hK hB

end FengWangKac.Sharp
