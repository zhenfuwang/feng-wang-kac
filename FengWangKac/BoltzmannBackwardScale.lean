import FengWangKac.BoltzmannBackwardMass

/-! # Choice of spatial scales in the terminal time window -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

/-- At height M, the time window has length M^(-p₀). We compare balls
of radius M^(-z₀) with the larger scale M^(-z₁) propagated from its end. -/
structure Scales (κ δ m p₀ j₀ z₀ z₁ : ℝ) : Prop where
  positive : 0 < κ
  fine : κ < j₀
  coarse : j₀ ≤ m
  dimension : j₀ < 3
  small : 0 < z₀
  large : 0 < z₁
  crossover : z₀ * (3-j₀) = 1
  time : z₁ * δ = p₀
  gain : z₀*j₀ ≤ z₁*m

theorem choose_scales (hk : 0 < κ) (hu : κ < 3) (hd : 0 < δ)
    (hm : κ < m) (hp : 0 < p₀) (he : κ * δ < (3-κ) * p₀ * m) :
    ∃ j₀ z₀ z₁, Scales κ δ m p₀ j₀ z₀ z₁ := by
  have ht : 0 < m := hk.trans hm
  have hh : 0 < δ+p₀*m := by positivity
  have hi : κ < 3*p₀*m/(δ+p₀*m) := (lt_div_iff₀ hh).mpr (by linarith only [he])
  obtain ⟨j,hj,hj'⟩ := exists_between (lt_min (lt_min hu hm) hi)
  obtain ⟨⟨hdim,hcoarse⟩,hbound⟩ := (lt_min_iff.mp hj').imp_left lt_min_iff.mp
  have hj₀ := sub_pos.mpr hdim
  refine ⟨j,(3-j)⁻¹,p₀/δ,hk,hj,hcoarse.le,hdim,by positivity,by positivity,
    inv_mul_cancel₀ hj₀.ne',div_mul_cancel₀ _ hd.ne',?_⟩
  rw [inv_mul_eq_div,div_mul_eq_mul_div,div_le_div_iff₀ hj₀ hd]
  linarith only [(lt_div_iff₀ hh).mp hbound]

namespace Scales

variable (H : Scales κ δ m p₀ j₀ z₀ z₁)
include H

theorem small_bound (hM : 1 ≤ M) (hr : 0 < r) (hu : r ≤ M^(-z₀)) :
    M * r^3 ≤ r^j₀ := by
  have hM' := zero_lt_one.trans_le hM
  have hb := rpow_le_rpow hr.le hu (sub_nonneg.mpr H.dimension.le)
  rw [← rpow_mul hM'.le,neg_mul,H.crossover,rpow_neg_one] at hb
  have hi := mul_le_mul_of_nonneg_left hb hM'.le
  rw [mul_inv_cancel₀ hM'.ne'] at hi
  rw [← show r^(3:ℝ) = r^3 from rpow_ofNat _ _,
      show (3:ℝ) = (3-j₀)+j₀ by ring,rpow_add hr,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by simpa [mul_comm] using hi)

theorem intermediate_bound (hM : 1 ≤ M) (hu : M^(-z₀) ≤ r) :
    (M^(-z₁))^m ≤ r^j₀ := by
  have hM' := zero_lt_one.trans_le hM
  refine le_trans ?_ (rpow_le_rpow (by positivity : 0 ≤ M^(-z₀)) hu
    (H.positive.trans H.fine).le)
  rw [← rpow_mul hM'.le,← rpow_mul hM'.le,neg_mul,neg_mul]
  exact rpow_le_rpow_of_exponent_le hM (neg_le_neg H.gain)

theorem duration (hM : 1 ≤ M) : M^(-p₀) = (M^(-z₁))^δ := by
  rw [← rpow_mul (zero_le_one.trans hM),neg_mul,H.time]

end Scales

end Continuation.Backward
end FengWangKac.Boltzmann
