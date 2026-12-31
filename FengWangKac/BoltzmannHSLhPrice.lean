import FengWangKac.BoltzmannHSLhPower

/-! # Controlling score powers by the diagonal clipped Hessian -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Clipped
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

open Appendix.ClassicalUpgrade Higher
variable {i j : Fin 3} {ξ η₀ : Velocity} {Λ α η₁ κ n₀ : ℝ}
variable {u : ℝ → Velocity → ℝ}
variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : ℝ} {b : Angular} {W : Pair → ℝ} {S : Shell}


theorem absorption (hp : 1 < p) (hu : 2*p < 3) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (2*p-1)*s^(2*p-2)*t ≤ s^(2*p)/2 + 8*t^p := by
  have he : s^(2*p-2) = (s^2)^(p-1) := by
    rw [← Real.rpow_natCast_mul hs]
    norm_num
    rw [show 2*(p-1) = 2*p-2 by ring]
  have hh : 0 ≤ s^(2*p-2) := Real.rpow_nonneg hs _
  have hl : 0 ≤ t^p := Real.rpow_nonneg ht _
  have h₁ : (2*p-1)*s^(2*p-2)*t ≤ 2*s^(2*p-2)*t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hh) ht
  by_cases h : 4*t ≤ s^2
  · have h₂ : s^(2*p-2)*s^2 = s^(2*p) := by
      rcases hs.eq_or_lt with rfl|h'
      · simp [Real.zero_rpow (by linarith : 2*p ≠ 0)]
      rw [← Real.rpow_two s,← Real.rpow_add h',sub_add_cancel]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h hh,hl]
  have h₃ : s^(2*p-2)*t ≤ 4*t^p := by
    rw [he]
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (sq_nonneg s)
      (le_of_not_ge h) (by linarith : 0 ≤ p-1)) ht).trans ?_
    rw [Real.mul_rpow (by norm_num) ht,mul_assoc]
    have h₄ : t^(p-1)*t = t^p := by
      rcases ht.eq_or_lt with rfl|h'
      · simp [Real.zero_rpow (by linarith : p ≠ 0)]
      rw [← Real.rpow_add_one h'.ne',sub_add_cancel]
    rw [h₄]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 4) (by linarith : p-1 ≤ 1)).trans_eq (Real.rpow_one _)) hl
  linarith only [h₁,h₃,Real.rpow_nonneg hs (2*p)]

def scorePrice (f : Velocity → ℝ) (p : ℝ) (i : Fin 3) (v : Velocity) :=
  f v * |axis f i v|^(2*p)

theorem scorePrice_le (hf : LogSlice f c C a A L)
    (hp : 1 < p) (hu : 2*p < 3) (hd : DifferentiableAt ℝ (axis f i) v) :
    scorePrice f p i v ≤
      2 * flux f (powerTest (2*p) ∘ axis f i) (basis i) v + 16 * price f p i v := by
  have hq : 2 < 2*p := by linarith
  have he := (powerTest_deriv hq (axis f i v)).comp_hasFDerivAt v hd.hasFDerivAt
  rw [flux_eq hf he.differentiableAt,he.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Function.comp_apply]
  change _ ≤ 2 * (f v * (axis f i v * powerTest (2*p) (axis f i v) + _)) + _
  rw [powerTest_mul hq]
  have hc : -(fderiv ℝ (axis f i) v (basis i)) ≤ clip f i v := le_max_left _ _
  have hn : 0 ≤ clip f i v := le_max_right _ _
  have hm : 0 ≤ (2*p-1)*|axis f i v|^(2*p-2) :=
    mul_nonneg (by linarith) (by positivity)
  have hh := (mul_le_mul_of_nonneg_left hc hm).trans (absorption hp hu (abs_nonneg _) hn)
  unfold scorePrice price
  linarith only [mul_le_mul_of_nonneg_left hh (hf.density.pos v).le]

theorem score_estimate (hf : LogSlice f c C a A L)
    (hp : 1 < p) (hu : 2*p < 3) (hi : Expected volume (price f p i) K) :
    Expected volume (scorePrice f p i) (16*K) := by
  have hq : 2 < 2*p := by linarith
  obtain ⟨hj,hz⟩ := flux_identity hf (powerTest_field hf i hq hu)
    ((axis_diff hf.logControl i).mono fun v hv =>
      ((powerTest_deriv hq _).comp_hasFDerivAt v hv.hasFDerivAt).differentiableAt)
    (norm_basis i).le
  have h₁ : Integrable (scorePrice f p i) := by
    refine ((hj.const_mul 2).add'' (hi.integrable.const_mul 16)).mono' ?_ ?_
    · exact (hf.continuous.measurable.mul
        ((axis_cont hf i).measurable.abs.pow_const _)).aestronglyMeasurable
    filter_upwards [axis_diff hf.logControl i] with v hv
    rw [Real.norm_of_nonneg (show 0 ≤ scorePrice f p i v from
      mul_nonneg (hf.density.pos v).le (by positivity))]
    exact scorePrice_le hf hp hu hv
  refine ⟨h₁,(integral_mono_ae h₁ ((hj.const_mul 2).add'' (hi.integrable.const_mul 16))
    ((axis_diff hf.logControl i).mono fun v hv => scorePrice_le hf hp hu hv)).trans ?_⟩
  rw [integral_add (hj.const_mul 2) (hi.integrable.const_mul 16),
    integral_const_mul,integral_const_mul,hz,mul_zero,zero_add]
  exact mul_le_mul_of_nonneg_left hi.le (by norm_num)

end Fisher.Clipped
end FengWangKac.Boltzmann
