import FengWangKac.BoltzmannHSEnRemainder

/-! # A bound with an adjustable coefficient on the unknown mass growth -/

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

theorem collect (hν : ν₀ < 1) (hγ : VerySoft γ) (hs : 0 < s) (hs' : s ≤ 1)
    (hE : 1 ≤ E) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hH : 1 ≤ H) (hm : 1 ≤ m)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) :
    (H*s)^ν₀ * ((E*m)^γ)⁻¹ * D +
      (P * (m^4*(H*s)) + Q * m^7 * (J/H*s^ν₀)) ≤
      (E^3+P+Q)*m^7*(H*(1+D) + J/H)*s^ν₀ := by
  have h' := zero_lt_one.trans_le hH
  have h₀ := zero_lt_one.trans_le hm
  have h₁ := zero_lt_one.trans_le hE
  have he : m^4 ≤ m^7 := pow_le_pow_right₀ hm (by decide)
  have hy : (H*s)^ν₀ ≤ H*s^ν₀ := by
    rw [Real.mul_rpow h'.le hs.le]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hH hν.le).trans_eq
      (Real.rpow_one H)) (by positivity)
  have hz : s ≤ s^ν₀ := (Real.rpow_one s).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hs hs' hν.le)
  have hx := (Two.factor_bound hγ hE hm).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  have ht : (H*s)^ν₀ * ((E*m)^γ)⁻¹ * D ≤ (H*s^ν₀)*(E^3*m^7)*D := by gcongr
  have hr : P*(m^4*(H*s)) ≤ P*(m^7*(H*s^ν₀)) := by gcongr
  linarith only [ht,hr,show 0 ≤ E^3*m^7*(H+J/H)*s^ν₀ by positivity,
    show 0 ≤ P*m^7*(H*D+J/H)*s^ν₀ by positivity,
    show 0 ≤ Q*m^7*(H*(1+D))*s^ν₀ by positivity]

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
