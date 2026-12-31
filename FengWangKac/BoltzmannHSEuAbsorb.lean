import FengWangKac.BoltzmannHSEuCollision

/-! # Recovery of angular damping at large velocities -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
variable {g₁ g₂ : Velocity → ℝ} {i' k₀ k₁ n₀ n₁ : ℕ}
variable {k₂ k₃ : ℕ}
def spaceCost (k : ℕ) (R d : ℝ) := 3^4*((2^k+1)*R)^(d^2)

theorem location (hm : Peak d Z h ξ v g) (hd : Margin d) (hk : Deep d k₀)
    (hz : 1 ≤ Z) (hR : 0 < R) (hu : Size k₀ (R*Z) g) :
    HigherOrder.radius v^4 * h^(3*d^2) ≤ spaceCost k₀ R d := by
  have hZ := zero_lt_one.trans_le hz
  have hh := hm.range
  have h₁ := hh.1
  have ht := inc_size hu (hm.displacement.trans hh.2) v
  have hl : h^(1-d) ≤ (2^k₀+1)*R*tail k₀ v := by
    have hi := ((le_abs_self _).trans ht)
    rw [hm.attained,height] at hi
    exact le_of_mul_le_mul_left (hi.trans_eq (by ring)) hZ
  have h₂ : h ≤ h^(1-d) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge h₁ hh.2 (show 1-d ≤ 1 by linarith [hd.pos])
  have h₃ := (Real.rpow_le_rpow_of_exponent_ge h₁ hh.2
    (show d^2 ≤ 3*d^2 by nlinarith [sq_nonneg d])).trans
    (Real.rpow_le_rpow h₁.le (h₂.trans hl) (sq_nonneg d))
  rw [Real.mul_rpow (by positivity) (tail_pos _ _).le] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left
    ((hk.tail_bound v).trans (tail_anti (by decide : 4 ≤ 8) v)) (by positivity))
  have hv := bracket_pos v
  have hr : HigherOrder.radius v ≤ 3*bracket v := by
    unfold HigherOrder.radius
    linarith only [bracket_ge_one v,norm_le_bracket v]
  refine (mul_le_mul (pow_le_pow_left₀ (HigherOrder.radius_pos v).le hr 4)
    h₄ (by positivity) (by positivity)).trans_eq ?_
  rw [tail,spaceCost]
  field_simp

theorem demand_growth (hd : Margin d) (hz : 1 ≤ Z) (hh : h ∈ Ioc (0:ℝ) 1) :
    Z^d*height d Z h ≤ demand d Z h := by
  have hZ := zero_lt_one.trans_le hz
  have h₁ : 1 ≤ h^(-(d^2)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
      (neg_nonpos.mpr (sq_nonneg d))
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le hz (show d ≤ 2*d by linarith [hd.pos])).trans
      (le_mul_of_one_le_right (by positivity) h₁)) (height_pos hZ hh.1 d).le

theorem collect (hm : Peak d Z h ξ v g) (hd : Margin d) (hk : Deep d k₀)
    (hz : 1 ≤ Z) (hR : 0 < R) (hu : Size k₀ (R*Z) g)
    (hc : 0 < c) (A : ℝ) (b : Angular)
    (hU : |U| *sweep*spaceCost k₀ R d / floorCost c A ≤ Z^d) :
    U*levy b d Z h ≤ credit b c A d Z h v := by
  have hZ := zero_lt_one.trans_le hz
  have hp := hm.range.1
  have ht := location hm hd hk hz hR hu
  have h₁ := sweep_pos
  have h₂ := floorCost_pos hc A
  have h₃ := HigherOrder.radius_pos v
  have h₄ : 0 ≤ stripMass b d Z h := measureReal_nonneg
  have h₅ := height_pos hZ hp d
  have hi : U*Z^(-2*d)*h^(3*d^2) ≤ floorCost c A/(sweep*HigherOrder.radius v^4) := by
    rw [le_div_iff₀ (by positivity)]
    have hj := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ |U| *sweep)
    have hl := (div_le_iff₀ h₂).mp hU
    have ha : Z^(-2*d) ≤ (Z^d)⁻¹ := by
      rw [← Real.rpow_neg hZ.le]
      exact Real.rpow_le_rpow_of_exponent_le hz (by linarith [hd.pos])
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self U) ha (by positivity) (by positivity))
      (by positivity)) (by positivity))
    have he : 0 < Z^d := by positivity
    field_simp
    linarith only [hl,hj]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hi h₄) h₅.le).trans_eq ?_)
  · unfold levy; ring
  unfold credit
  ring


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
