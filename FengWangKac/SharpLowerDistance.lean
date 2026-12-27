import FengWangKac.SharpLowerTest
import FengWangKac.Pinsker

/-! # Matching distance and entropy bounds from a test of fourth order -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}

def distanceConstant (a D M : ℝ) := a^2 / (√(2*D) * √M + 1)

theorem distanceConstant_pos (ha : 0 < a) (D M : ℝ) : 0 < distanceConstant a D M := by
  unfold distanceConstant
  positivity

theorem distance_of_gap {s : ℝ} (hs : 0 < s) (ha : 0 < a) (hD : 0 ≤ D)
    (h : EntropyPair F G) (hm : AEMeasurable X volume)
    (hi : Integrable (fun v => (F v + G v) * X v ^ 4))
    (hd : totalEntropy F G ≤ D * s^2) (hb : (∫ v, (F v + G v) * X v ^ 4) ≤ M)
    (he : a * s ≤ |gap F G X|) :
    distanceConstant a D M * s ≤ ∫ v, |F v - G v| := by
  have h₁ := pow_le_pow_left₀ (mul_pos ha hs).le he 2
  rw [sq_abs,mul_pow] at h₁
  have h₂ := h₁.trans (fourth_test h hm hi hd hb)
  rw [← mul_assoc (2:ℝ),sqrt_mul (by positivity),sqrt_sq hs.le] at h₂
  have h₃ : 0 ≤ ∫ v, |F v - G v| := integral_nonneg (fun v => abs_nonneg _)
  unfold distanceConstant
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hs
  linarith only [h₂,mul_nonneg h₃ hs.le]

theorem entropy_of_distance {s : ℝ} (hs : 0 ≤ s) (ha : 0 < a)
    (hn : 0 < n) (h : EntropyPair F G)
    (hd : a * s ≤ ∫ v, |F v - G v|) :
    a^2 / 2 * s^2 ≤ totalEntropy F G := by
  have he := hd.trans (h.pinsker hn)
  rw [mul_assoc,← totalEntropy_eq hn] at he
  have hb := pow_le_pow_left₀ (mul_nonneg ha.le hs) he 2
  rw [mul_pow,sq_sqrt (mul_nonneg zero_le_two h.totalEntropy_nonneg)] at hb
  linarith only [hb]

end FengWangKac.Sharp.Lower
