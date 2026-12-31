import FengWangKac.BoltzmannHSEtFamily

/-! # Common radial and Hölder budgets for all differentiated factors -/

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
theorem Family.positive (H : Family n k₀ d R Z f) : 0 < R :=
  zero_lt_one.trans_le H.large

theorem Family.fields (H : Family n k₀ d R Z f) (hd : Margin d) (hz : 1 ≤ Z)
    (hw : Fits xs 1) (hn : xs.length ≤ n) :
    (∀ v, |directions xs f v| ≤ R*Z^d) ∧ Size k₀ (R*Z) (directions xs f) ∧
      Increments d (R*Z) (directions xs f) := by
  have hR := H.positive
  have hZ := zero_lt_one.trans_le hz
  rcases lt_or_eq_of_le hn with hl|he
  · obtain ⟨hu,hi⟩ := H.below xs hw hl
    refine ⟨fun v => (hu.bound v).trans
      (le_mul_of_one_le_right hR.le (Real.one_le_rpow hz hd.pos.le)),
      smaller_size hi le_rfl (le_mul_of_one_le_right hR.le hz),?_⟩
    intro p ξ hp hx v
    exact (hu.step v ξ).trans (mul_le_mul (le_mul_of_one_le_right hR.le hz)
      (Real.rpow_le_rpow (norm_nonneg _) hx hd.holder.1.le)
      (by positivity) (by positivity))
  obtain ⟨hu,hi,ht⟩ := H.top xs hw he
  refine ⟨hu,hi,?_⟩
  intro p ξ hp hx v
  exact (ht hp hx v).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hZ.le H.large) (Real.rpow_nonneg hp.1.le _))

theorem Family.smooth (H : Family n k₀ d R Z f) (hd : Margin d) (hz : 1 ≤ Z)
    (hw : Fits xs 1) (hn : xs.length ≤ n) :
    Mod d (2*R*Z) (directions xs f) := by
  obtain ⟨hu,_,hi⟩ := H.fields hd hz hw hn
  have hR := H.positive
  have hZ := zero_lt_one.trans_le hz
  apply hi.mod hd hu
  · have hh : Z^d ≤ Z := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hz (show d ≤ 1 by linarith [hd.upper])
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  linarith only [mul_nonneg hR.le hZ.le]

theorem Family.size (H : Family n k₀ d R Z f) (hd : Margin d) (hk : Deep d k₀)
    (hz : 1 ≤ Z) (hw : Fits xs 1) (hn : xs.length ≤ n) :
    Size 8 (R*Z^(2*d)) (directions xs f) := by
  obtain ⟨hu,hi,_⟩ := H.fields hd hz hw hn
  have hR := H.positive
  have hZ := zero_lt_one.trans_le hz
  have h₁ := le_mul_of_one_le_right hR.le (Real.one_le_rpow hz hd.pos.le)
  refine smaller_size (trade hd hk hu
    (smaller_size hi le_rfl (mul_le_mul_of_nonneg_right h₁ hZ.le)) hZ) le_rfl ?_
  rw [mul_assoc,← Real.rpow_add hZ]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz
    (show d+d^2 ≤ 2*d by nlinarith [hd.pos,hd.upper])) hR.le

theorem Family.shift (H : Family n k₀ d R Z f) (hd : Margin d) (hk : Deep d k₀)
    (hz : 1 ≤ Z) (hw : Fits xs 1) (hn : xs.length ≤ n)
    (hh : h ∈ Ioc (0:ℝ) 1) (hx : ‖ξ‖ ≤ h) :
    Size 8 ((2^k₀+1)*R*height d Z h*h^(-(d^2))) (inc ξ (directions xs f)) := by
  obtain ⟨_,hi,ht⟩ := H.fields hd hz hw hn
  rw [height,← mul_assoc,mul_assoc (2^k₀+1) R Z]
  exact inc_trade hd hk hh hx hi (ht hh hx)

theorem Family.lower_shift (H : Family n k₀ d R Z f) (hd : Margin d) (hk : Deep d k₀)
    (hw : Fits xs 1) (hn : xs.length < n)
    (hh : h ∈ Ioc (0:ℝ) 1) (hx : ‖ξ‖ ≤ h) :
    Size 8 ((2^k₀+1)*R*h^(1-d)*h^(-(d^2))) (inc ξ (directions xs f)) := by
  obtain ⟨hu,hi⟩ := H.below xs hw hn
  exact inc_trade hd hk hh hx hi (fun v => (hu.step v ξ).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx hd.holder.1.le)
      H.positive.le))


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
