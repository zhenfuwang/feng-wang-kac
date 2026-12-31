import FengWangKac.BoltzmannHSEtDerivative

/-! # Conversion of weak spatial decay to a uniform radial bound -/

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
def Deep (d : ℝ) (k₀ : ℕ) : Prop := 8 ≤ (k₀:ℝ)*d^2

theorem Deep.exists (hd : Margin d) (j : ℕ) :
    ∃ k₀, Deep d k₀ ∧ j ≤ k₀ := by
  obtain ⟨k,hk⟩ := exists_nat_ge (8 / d^2)
  refine ⟨max k j,?_,le_max_right _ _⟩
  exact (div_le_iff₀ (pow_pos hd.pos _)).mp
    (hk.trans (Nat.cast_le.mpr (le_max_left _ _)))

theorem Deep.pos (hk : Deep d k₀) : 0 < k₀ := by
  by_contra! hn
  rw [Deep,Nat.eq_zero_of_le_zero hn] at hk
  norm_num at hk

theorem Deep.tail_bound (hk : Deep d k₀) (v : Velocity) :
    (tail k₀ v)^(d^2) ≤ tail 8 v := by
  have hv := bracket_pos v
  have h₀ : (bracket v ^ k₀)^(d^2) = bracket v^((k₀:ℝ)*d^2) := by
    rw [Real.rpow_mul hv.le,Real.rpow_natCast]
  rw [tail,tail,Real.inv_rpow (by positivity),h₀]
  have hi := Real.rpow_le_rpow_of_exponent_le (bracket_ge_one v) hk
  rw [Real.rpow_ofNat] at hi
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hi

theorem trade (hd : Margin d) (hk : Deep d k₀)
    (hM : ∀ v, |f v| ≤ M) (hP : Size k₀ (M*P) f) (hp : 0 < P) :
    Size 8 (M*P^(d^2)) f := by
  have hm := (abs_nonneg _).trans (hM 0)
  intro v
  have ht := tail_pos k₀ v
  have hh : |f v| ≤ M*(P*tail k₀ v)^(d^2) := by
    rcases le_total (P*tail k₀ v) 1 with h|h
    · have hi : P*tail k₀ v ≤ (P*tail k₀ v)^(d^2) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (mul_pos hp ht) h
          (show d^2 ≤ 1 by nlinarith [hd.pos,hd.upper])
      exact (hP v).trans (by rw [mul_assoc]; gcongr)
    exact (hM v).trans (le_mul_of_one_le_right hm (Real.one_le_rpow h (sq_nonneg _)))
  rw [Real.mul_rpow hp.le ht.le,← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (hk.tail_bound v) (by positivity))

theorem inc_size (hf : Size k₀ M f) (hx : ‖ξ‖ ≤ 1) :
    Size k₀ ((2^k₀+1)*M) (inc ξ f) := by
  intro v
  have hm := (abs_nonneg _).trans (hf.bound 0)
  exact (abs_sub _ _).trans ((add_le_add
    ((hf (v+ξ)).trans (mul_le_mul_of_nonneg_left (tail_local _ hx _) hm))
    (hf v)).trans_eq (by ring))

theorem inc_trade (hd : Margin d) (hk : Deep d k₀)
    (hh : h ∈ Ioc (0:ℝ) 1) (hx : ‖ξ‖ ≤ h) (hf : Size k₀ M f)
    (hi : ∀ v, |inc ξ f v| ≤ M*h^(1-d)) :
    Size 8 ((2^k₀+1)*M*h^(1-d)*h^(-(d^2))) (inc ξ f) := by
  have hm := (abs_nonneg _).trans (hf.bound 0)
  have hp := hh.1
  have h₁ : 1 ≤ h^(1-d)*h⁻¹ := by
    rw [← div_eq_mul_inv,one_le_div hp]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hh.2
      (show 1-d ≤ 1 by linarith [hd.pos])
  have h₂ : ∀ v, |inc ξ f v| ≤ (2^k₀+1)*M*h^(1-d) := fun v =>
    (hi v).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hm
      (le_add_of_nonneg_left (by positivity))) (by positivity))
  have h₃ : Size k₀ ((2^k₀+1)*M*h^(1-d)*h⁻¹) (inc ξ f) := by
    intro v
    rw [mul_assoc _ (h^(1-d))]
    exact (inc_size hf (hx.trans hh.2) v).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₁)
        (tail_pos _ _).le)
  have he := trade hd hk h₂ h₃ (inv_pos.mpr hp)
  rw [Real.inv_rpow hp.le,← Real.rpow_neg hp.le] at he
  exact he


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
