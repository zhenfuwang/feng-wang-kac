import FengWangKac.BoltzmannHSEnMass

/-! # Balancing both mass costs at a large comparison ratio -/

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

theorem outer_scale (hν : ν₀ < 1) (hE : 0 < E) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    ((1+E*m)*H)^(2+ν₀) ≤ (1+E)^3*m^3*H^3 := by
  have hp := zero_lt_one.trans_le hm
  have hx : 1 ≤ (1+E*m)*H :=
    one_le_mul_of_one_le_of_one_le (by linarith [mul_pos hE hp]) hH
  have he := Real.rpow_le_rpow_of_exponent_le hx
    (show 2+ν₀ ≤ ((3:ℕ):ℝ) by push_cast; linarith)
  rw [Real.rpow_natCast,mul_pow] at he
  rw [← mul_pow]
  have hy : 1 + E * m ≤ (1+E)*m := by linarith
  exact he.trans (by gcongr)

theorem small_mass {r₀ : ℝ} (hs : 0 < s) (h₀ : r₀ ≤ s)
    (hr : 0 < r) (hm : 1 ≤ m) (hH : 1 ≤ H)
    (hg : Growth f x r₀ (2+ν₀) J) (hJ : 0 ≤ J) :
    1/(H⁻¹*(H*s)^2*(r/m^2)^2) * (∫ v in closedBall x s, f v) ≤
      (1/r^2)*m^7*(J/H*s^ν₀) := by
  have hp := zero_lt_one.trans_le hm
  have hq := zero_lt_one.trans_le hH
  refine (mul_le_mul_of_nonneg_left (hg _ h₀) (by positivity)).trans ?_
  rw [Real.rpow_add hs,Real.rpow_two]
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (show (4:ℕ) ≤ 7 by decide))
      (show 0 ≤ 1/r^2 by positivity)) (by positivity))

theorem wide_mass {r₀ : ℝ} (hν : ν₀ < 1) (hs : 0 < s) (h₀ : r₀ ≤ s)
    (hE : 0 < E) (hr : 0 < r) (hm : 1 ≤ m) (hH : 1 ≤ H)
    (hg : Growth f x r₀ (2+ν₀) J) (hJ : 0 ≤ J) :
    1/((H*s)^2/(H⁻¹)^6*(r/m^2)^2) * (∫ v in closedBall x ((1+E*m)*(H*s)), f v) ≤
      ((1+E)^3/r^2)*m^7*(J/H*s^ν₀) := by
  have hp := zero_lt_one.trans_le hm
  have hq := zero_lt_one.trans_le hH
  have hx := (h₀.trans (le_mul_of_one_le_left hs.le hH)).trans
    (le_mul_of_one_le_left (mul_pos hq hs).le (by linarith [mul_pos hE hp] : 1 ≤ 1+E*m))
  have hh := hg _ hx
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

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
