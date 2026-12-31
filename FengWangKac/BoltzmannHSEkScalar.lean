import FengWangKac.BoltzmannHSEkTime

/-! # A pointwise three-factor inequality for dual cubic tests -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Temporal
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.ClassicalUpgrade

variable {v w z : Velocity} {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {B C D I K L M T a c A s t r γ ν₀ l Λ : ℝ}
variable {β : ℝ → ℝ} {b : Angular} {X : Spin}

namespace Dual

variable {x y z h j F G : ℝ}

theorem three (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) {a : ℝ}
    (ha : a^3 ≤ x*y*z) : a ≤ x+y+z := by
  by_contra! h
  have h₀ := add_nonneg (add_nonneg hx hy) hz
  have he : x*y*z ≤ (x+y+z)^3 := by
    rw [pow_succ,sq]
    gcongr <;> linarith
  exact (not_lt_of_ge (ha.trans he)) (pow_lt_pow_left₀ h h₀ (by decide))

theorem pair (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : h^3 ≤ x^2) :
    h*y ≤ x+y^3 := by
  by_contra! he
  have hn := pow_nonneg hy 3
  have ht : (h*y)^3 ≤ (x+y^3)^3 := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right hh hn).trans ?_
    rw [pow_succ (x+y^3)]
    gcongr <;> linarith
  exact (not_lt_of_ge ht) (pow_lt_pow_left₀ he (by positivity) (by decide))

theorem near (hγ : VerySoft γ) (hr : 0 < r) (hu : r < 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hh : h^3 ≤ x^2) :
    r*h*y^2 ≤ x+y^3+r^(-γ)*(x*y^3) := by
  refine three hx (by positivity) (by positivity) ?_
  have hk := Real.rpow_le_rpow_of_exponent_ge hr hu.le
    (show -γ ≤ ((3:ℕ):ℝ) by push_cast; linarith [hγ.1])
  rw [Real.rpow_natCast] at hk
  calc
    _ = r^3*h^3*(y^2)^3 := by ring
    _ ≤ r^3*x^2*(y^2)^3 := by gcongr
    _ ≤ r^(-γ)*x^2*(y^2)^3 := by gcongr
    _ = _ := by ring

theorem near_linear (hγ : VerySoft γ) (hr : 0 < r) (hu : r < 1) (hy : 0 ≤ y) :
    r*y ≤ 1 + r^(-γ)*y^3 := by
  have hk := Real.rpow_le_rpow_of_exponent_ge hr hu.le
    (show -γ ≤ ((3:ℕ):ℝ) by push_cast; linarith [hγ.1])
  rw [Real.rpow_natCast] at hk
  have h : r*y ≤ 1 + (r*y)^3 := by
    rcases le_total (r*y) 1 with h|h
    · exact le_add_of_le_of_nonneg h (by positivity)
    exact le_add_of_nonneg_of_le zero_le_one (le_self_pow₀ h (by decide))
  rw [mul_pow] at h
  exact h.trans (by gcongr)

theorem scalar (hγ : VerySoft γ) (hr : 0 ≤ r) (hp : 0 ≤ x) (hq : 0 ≤ y)
    (hh : 0 ≤ h) (hj : 0 ≤ j) (hz : 0 ≤ z)
    (hx : x+x^3+h ≤ F) (hy : y+y^3+j ≤ G)
    (h₁ : h^3 ≤ F^2) (h₂ : j^3 ≤ G^2) :
    r*(h*y + j*x)*z ≤ 3*((if r < 1 then 1 else 0)*(F+G+z^3) +
      r^(-γ)*((F+z^3)*G)) := by
  have hF : 0 ≤ F := (by positivity : 0 ≤ x+x^3+h).trans hx
  have hG : 0 ≤ G := (by positivity : 0 ≤ y+y^3+j).trans hy
  have hk : 0 ≤ r^(-γ) := by positivity
  have hx' : x^3 ≤ F := by linarith
  have hy' : y^3 ≤ G := by linarith
  have h₃ : h*z ≤ F+z^3 := pair hF hz h₁
  rcases hr.eq_or_lt with he|hr
  · rw [← he,if_pos zero_lt_one,zero_mul,zero_mul]
    positivity
  split_ifs with hu
  · have ha := mul_le_mul (near_linear hγ hr hu hq) h₃ (by positivity) (by positivity)
    have hb := mul_le_mul_of_nonneg_right
      (show x*z ≤ x^2+z^2 by nlinarith [sq_nonneg (x-z)]) (show 0 ≤ r*j by positivity)
    have hc := near hγ hr hu hG hp h₂
    have hd := near hγ hr hu hG hz h₂
    have hh₁ := mul_le_mul_of_nonneg_left hy' (show 0 ≤ r^(-γ)*(F+z^3) by positivity)
    have hh₂ := mul_le_mul_of_nonneg_left hx' (show 0 ≤ r^(-γ)*G by positivity)
    linarith only [ha,hb,hc,hd,hh₁,hh₂,hx',hF,hG,pow_nonneg hz 3,
      show 0 ≤ r^(-γ)*(F+z^3)*G by positivity]
  have hu' := le_of_not_gt hu
  have he : r ≤ r^(-γ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hu'
      (show (1:ℝ) ≤ -γ by linarith [hγ.2])
  have hp₁ := mul_le_mul h₃ (show y ≤ G by linarith [pow_nonneg hq 3]) hq (by positivity)
  have hp₂ : x*z ≤ F+z^3 := by
    rcases le_total z 1 with h|h
    · linarith [mul_le_of_le_one_right hp h,pow_nonneg hp 3,pow_nonneg hz 3]
    rcases le_total x 1 with h'|h'
    · linarith [mul_le_of_le_one_left hz h',le_self_pow₀ h (show (3:ℕ) ≠ 0 by decide)]
    nlinarith [le_self_pow₀ h (show (3:ℕ) ≠ 0 by decide),
      show x^2 ≤ x^3 from pow_le_pow_right₀ h' (by decide),
      show z^2 ≤ z^3 from pow_le_pow_right₀ h (by decide),sq_nonneg (x-z)]
  have hp₃ := mul_le_mul hp₂ (show j ≤ G by linarith [pow_nonneg hq 3]) hj (by positivity)
  have hp₄ := mul_le_mul_of_nonneg_right he (show 0 ≤ (F+z^3)*G by positivity)
  linarith only [mul_le_mul_of_nonneg_left hp₁ hr.le,mul_le_mul_of_nonneg_left hp₃ hr.le,
    hp₄,show 0 ≤ r^(-γ)*(F+z^3)*G by positivity]

end Dual

end Fisher.Temporal
end FengWangKac.Boltzmann
