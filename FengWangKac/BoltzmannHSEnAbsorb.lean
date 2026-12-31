import FengWangKac.BoltzmannHSEnPair

/-! # Absorption by choosing the ratio after the aperture -/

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

theorem absorb {r₀ : ℝ} (hν : 0 < ν₀) (hu : ν₀ < 1)
    (hr₀ : 0 < r₀) (hD : 0 ≤ D) (hC : 0 < C) (hN : 0 < M)
    (hg : ∀ v, 0 ≤ g v) (hi : Integrable g) (hk : (∫ v, g v) ≤ K)
    (hm : ∀ J, Growth g x r₀ ν₀ J → Growth f x r₀ (2+ν₀) (M*J))
    (hs : ∀ H ≥ (1:ℝ), ∀ J ≥ (0:ℝ), Growth f x r₀ (2+ν₀) J →
      ∀ s ≥ r₀, H*s ≤ 1/4 →
        (∫ v in closedBall x s, g v) ≤ C*(H*(1+D)+J/H)*s^ν₀) :
    Growth g x r₀ ν₀ (2*((C+4*|K|)*(1+2*C*M)*(1+D))) := by
  let H := 1+2*C*M
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hH' := zero_lt_one.trans_le hH
  refine iterate_growth hr₀ hν hi hg (fun J hJ hj s h₀ => ?_)
  have hp := hr₀.trans_le h₀
  by_cases h : H*s ≤ 1/4
  · have hx : C*(M*J/H) ≤ J/2 := by
      rw [← mul_div_assoc,div_le_iff₀ hH']
      unfold H
      linarith only [hJ]
    refine (hs H hH _ (mul_nonneg hN.le hJ) (hm J hj) s h₀ h).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [mul_add C]
    refine add_le_add ?_ hx
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hH'.le)
        (by positivity)
  have ht : 1/4 ≤ H*s^ν₀ := by
    rcases le_total s 1 with h₁|h₁
    · exact (le_of_not_ge h).trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_one s).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge hp h₁ hu.le)) hH'.le)
    exact le_trans (by norm_num : (1:ℝ)/4 ≤ 1)
      (one_le_mul_of_one_le_of_one_le hH (Real.one_le_rpow h₁ hν.le))
  have hh : 0 ≤ H*s^ν₀ := by positivity
  refine (setIntegral_le_integral hi (ae_of_all _ hg)).trans
    ((hk.trans (le_abs_self _)).trans ?_)
  change |K| ≤ ((C+4*|K|)*H*(1+D) + J/2)*s^ν₀
  linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg K),show 0 ≤ C*(H*s^ν₀) by positivity,
    show 0 ≤ (C+4*|K|)*D*(H*s^ν₀) by positivity,show 0 ≤ J*s^ν₀ by positivity]

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
