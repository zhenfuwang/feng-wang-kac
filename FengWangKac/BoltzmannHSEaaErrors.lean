import FengWangKac.BoltzmannHSEaaHardy

/-! # The two local mass charges at one scale -/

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


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}

theorem small_mass (hs : 0 < s)
    (hr : 0 < r) (hm : 1 ≤ m) (hH : 1 ≤ H)
    (hg : (∫ v in closedBall x s, f v) ≤ J*s^(2+ν₀)) (hJ : 0 ≤ J) :
    1/(H⁻¹*(H*s)^2*(r/m^2)^2) * (∫ v in closedBall x s, f v) ≤
      (1/r^2)*m^7*(J/H*s^ν₀) := by
  have hp := zero_lt_one.trans_le hm
  have hq := zero_lt_one.trans_le hH
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
  rw [Real.rpow_add hs,Real.rpow_two]
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (show (4:ℕ) ≤ 7 by decide))
      (show 0 ≤ 1/r^2 by positivity)) (by positivity))

theorem wide_mass (hν : ν₀ < 1) (hs : 0 < s)
    (hE : 0 < E) (hr : 0 < r) (hm : 1 ≤ m) (hH : 1 ≤ H)
    (hg : (∫ v in closedBall x ((1+E*m)*(H*s)), f v) ≤ J*((1+E*m)*(H*s))^(2+ν₀)) (hJ : 0 ≤ J) :
    1/((H*s)^2/(H⁻¹)^6*(r/m^2)^2) * (∫ v in closedBall x ((1+E*m)*(H*s)), f v) ≤
      ((1+E)^3/r^2)*m^7*(J/H*s^ν₀) := by
  have hp := zero_lt_one.trans_le hm
  have hq := zero_lt_one.trans_le hH
  have hh := hg
  rw [← mul_assoc,Real.mul_rpow (by positivity) hs.le, Real.rpow_add hs,
    Real.rpow_two] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (outer_scale hν hE hm hH) (by positivity)) hJ)
  rw [← mul_assoc (1+E*m) H s]
  refine (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 1/((H*s)^2/(H⁻¹)^6*(r/m^2)^2) by positivity)).trans ?_
  calc
    _ = ((1+E)^3/r^2)*m^7*(J/H^5*s^ν₀) := by field_simp
    _ ≤ _ := by
      have hy : H ≤ H^5 := by simpa using pow_le_pow_right₀ hH (show (1:ℕ) ≤ 5 by decide)
      gcongr

theorem scaled_remainder (hf : LogSlice f c C a A L)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ K)
    (hν : ν₀ < 1) (hs : 0 < s) (hδ : H*s ≤ 1/4)
    (hE : 0 < E) (hr : 0 < r) (hm : 1 ≤ m) (hH : 1 ≤ H)
    (hg : (∫ v in closedBall x s, f v) ≤ J*s^(2+ν₀))
    (hg' : (∫ v in closedBall x ((1+E*m)*(H*s)), f v) ≤ J*((1+E*m)*(H*s))^(2+ν₀)) (hJ : 0 ≤ J) :
    (∫ p, remainder f x s H⁻¹ (H*s) (r/m^2) (E*m) p) ≤
      firstCost K B E * (m^4*(H*s)) + massCost E r * m^7 * (J/H*s^ν₀) := by
  have hq := zero_lt_one.trans_le hH
  rw [remainder_integral hf,add_assoc (_+_)]
  refine add_le_add (first_error hf hB hi ⟨mul_pos hq hs,hδ⟩ hE hm x) ?_
  conv_rhs => rw [massCost,add_mul,add_mul]
  exact add_le_add (small_mass hs hr hm hH hg hJ) (wide_mass hν hs hE hr hm hH hg' hJ)

theorem collect (hν : ν₀ < 1) (hγ : VerySoft γ) (hs : 0 < s)
    (hE : 1 ≤ E) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hH : 1 ≤ H) (hm : 1 ≤ m)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) :
    (H*s)^ν₀ * ((E*m)^γ)⁻¹ * D +
      (P * (m^4*(H*s)) + Q * m^7 * (J/H*s^ν₀)) ≤
      (E^3+P+Q)*m^7*(H*(s^(1-ν₀)+D) + J/H)*s^ν₀ := by
  have h' := zero_lt_one.trans_le hH
  have h₀ := zero_lt_one.trans_le hm
  have h₁ := zero_lt_one.trans_le hE
  have he : m^4 ≤ m^7 := pow_le_pow_right₀ hm (by decide)
  have hy : (H*s)^ν₀ ≤ H*s^ν₀ := by
    rw [Real.mul_rpow h'.le hs.le]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hH hν.le).trans_eq
      (Real.rpow_one H)) (by positivity)
  have hx := (Two.factor_bound hγ hE hm).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  have ht : (H*s)^ν₀ * ((E*m)^γ)⁻¹ * D ≤ (H*s^ν₀)*(E^3*m^7)*D := by gcongr
  have hr : P*(m^4*(H*s)) ≤ P*(m^7*(H*(s^(1-ν₀)*s^ν₀))) := by
    rw [← Real.rpow_add hs,sub_add_cancel,Real.rpow_one]
    gcongr
  linarith only [ht,hr,show 0 ≤ E^3*m^7*(H*s^(1-ν₀)+J/H)*s^ν₀ by positivity,
    show 0 ≤ P*m^7*(H*D+J/H)*s^ν₀ by positivity,
    show 0 ≤ Q*m^7*(H*(s^(1-ν₀)+D))*s^ν₀ by positivity]

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
