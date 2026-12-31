import FengWangKac.BoltzmannHSEnIteration

/-! # Controlling a regularized Riesz potential from ball masses -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested
variable {H J G P Q V W' I j k ι : ℝ}

open Clipped

theorem inverse_compare (hr : 0 < r) (hs : 0 < s) (hp : 0 < P)
    (hy : s ≤ ‖y‖) :
    inverse P r y ≤ 2^P * inverse P s y := by
  have h : Clipped.radius s y ≤ 2*Clipped.radius r y := by
    unfold Clipped.radius
    linarith only [pow_le_pow_left₀ hs.le hy 2,sq_nonneg r]
  have hi := Real.rpow_le_rpow_of_nonpos (radius_pos hs _) h (neg_nonpos.mpr hp.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2:ℝ)^P))
  rw [Real.mul_rpow (by norm_num) (radius_pos hr _).le,← mul_assoc,← Real.rpow_add
    (by norm_num : (0:ℝ)<2),add_neg_cancel,Real.rpow_zero,one_mul]
  exact le_rfl

theorem double (hg : ∀ v, 0 ≤ g v) (hI : Integrable g)
    (hr : 0 < r) (hs : 0 < s) (hp : 0 < P) (x : Velocity) :
    (∫ v, weighted g x P r v) ≤ r^(-(2*P)) * (∫ v in closedBall x s, g v) +
      2^P * (∫ v, weighted g x P s v) := by
  have hi := (hI.indicator (show MeasurableSet (closedBall x s) from measurableSet_closedBall)).const_mul
    (r^(-(2*P)))
  have hj := (weighted_int hg hI hs hp x).const_mul (2^P)
  rw [← integral_indicator measurableSet_closedBall,← integral_const_mul,← integral_const_mul,
    ← integral_add hi hj]
  refine integral_mono (weighted_int hg hI hr hp x) (hi.add'' hj) fun v => ?_
  dsimp only
  by_cases hv : v ∈ closedBall x s
  · rw [indicator_of_mem hv]
    have hs' := inverse_pos hs P (v-x)
    unfold weighted
    rw [mul_comm (g v)]
    exact (mul_le_mul_of_nonneg_right (inverse_ceiling hr hp _) (hg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg (hg _) hs'.le)))
  rw [indicator_of_notMem hv,mul_zero,zero_add,weighted,weighted,mul_left_comm (2^P)]
  rw [mem_closedBall,dist_eq_norm] at hv
  exact mul_le_mul_of_nonneg_left (inverse_compare hr hs hp (le_of_not_ge hv)) (hg _)

theorem scale_choice (h : ν₀ < 2*P) :
    ∃ H ≥ (1:ℝ), 2^P * H^(ν₀-2*P) ≤ 1/2 := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr h)).const_mul ((2:ℝ)^P)
  rw [neg_sub,mul_zero] at ht
  exact (eventually_ge_atTop (1:ℝ) |>.and
    (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
