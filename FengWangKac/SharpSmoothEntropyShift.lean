import FengWangKac.SharpSmoothEntropyScalar

/-!
# Pointwise transfer from the shifted entropy

The shifted comparison is global. To remove smoothing we additionally
split at log a = 6 log N / (r - 1). Above this threshold one higher
moment absorbs both the logarithm and a factor N³.
-/

noncomputable section
open Real

namespace FengWangKac.Sharp

variable {a b n r : ℝ}

theorem shiftedEntropy_eq (a : ℝ) : shiftedEntropy a = 2 * entropyRemainder ((1+a)/2) := by
  unfold shiftedEntropy entropyRemainder
  ring

theorem shiftedEntropy_bounds (ha : 0 ≤ a) :
    (a-1)^2 / (1+a) ≤ 6 * shiftedEntropy a ∧
    entropyRemainder a ≤ 25 * shiftedEntropy a ∧ shiftedEntropy a ≤ entropyRemainder a := by
  let b := (1+a)/2
  have hb : 0 < b := by unfold b; positivity
  have h₀ : 2*b = 1+a := by unfold b; ring
  have h₁ := entropyRemainder_nonneg hb.le
  have h₂ := entropyRemainder_quadratic hb.le
  rw [shiftedEntropy_eq]
  change (a-1)^2 / (1+a) ≤ 6 * (2 * entropyRemainder b) ∧
    entropyRemainder a ≤ 25 * (2 * entropyRemainder b) ∧ 2 * entropyRemainder b ≤ _
  refine ⟨?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith only [h₂,mul_nonneg ha h₁,mul_nonneg (show 0 ≤ 1+a by positivity) h₁,
      show (a-1)^2 = 4*(b-1)^2 by unfold b; ring,
      show (1+b)*entropyRemainder b ≤ 3/2*(1+a)*entropyRemainder b from
        mul_le_mul_of_nonneg_right (by linarith) h₁]
  · rcases le_total b 2 with h | h
    · have h₃ : (a-b)^2 / (1+b) ≤ 2*entropyRemainder b := by
        rw [show a-b = b-1 by linarith,div_le_iff₀ (by positivity)]
        linarith only [h₂]
      linarith only [entropy_small ha hb.le h,h₁,h₃]
    linarith only [entropy_large ha h (by linarith)]
  have hw : a * log b - b + 1 ≤ entropyRemainder a := by
    rcases ha.eq_or_lt with rfl | ha
    · simp [entropyRemainder,hb.le]
    have he := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
    rw [Real.log_div hb.ne' ha.ne',sub_mul (b/a),div_mul_cancel₀ _ ha.ne'] at he
    unfold entropyRemainder
    linarith
  unfold entropyRemainder at hw ⊢
  linarith only [hw,Real.log_le_sub_one_of_pos hb,h₀,congrArg (· * log b) h₀]

theorem entropy_log_cutoff (ha : 0 ≤ a) (hb : 0 ≤ b)
    {L : ℝ} (hL : 0 ≤ L) (hx : log a ≤ L) :
    entropyRemainder a ≤ 50*entropyRemainder b + 6*(1+L)*((a-b)^2 / (1+b)) := by
  have hg : 0 ≤ (a-b)^2 / (1+b) := by positivity
  have he := entropyRemainder_nonneg hb
  rcases le_total b 2 with h | h
  · linarith only [entropy_small ha hb h,he,mul_nonneg hL hg]
  rcases le_total a (2*b) with hab | hab
  · linarith only [entropy_large ha h hab,mul_nonneg hL hg,hg]
  have hw : a ≤ 4*((a-b)^2 / (1+b)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (a-2*b),mul_le_mul_of_nonneg_left hab ha,
      mul_le_mul_of_nonneg_left h ha]
  have ht := mul_le_mul_of_nonneg_left hx ha
  unfold entropyRemainder at he ⊢
  linarith only [ht,mul_le_mul_of_nonneg_left hw hL,mul_nonneg hL hg,hg,h,hab,he]

end FengWangKac.Sharp
