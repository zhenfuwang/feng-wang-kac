import FengWangKac.BoltzmannHSEoParameters

/-! # Separating the inner loss and the annular dissipation powers -/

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

structure Scales (γ₀ ν σ k p q j α : ℝ) : Prop where
  law : Balance γ₀ ν σ k
  refined : k < j
  positive : 0 < α
  ordered : p < q
  outer : σ*j+22*α < p
  inner : 1-j*(γ₀+3)+3*α < ν*k
  negative : q + 3*α < ν*k

theorem choose_scales (H : Balance γ₀ ν₀ σ k)
    (hp : σ*k < p) (hq : p < q) (hu : q < ν₀*k) :
    ∃ j α, Scales γ₀ ν₀ σ k p q j α := by
  have hs := H.positive
  have h₁ : k < p/σ := (lt_div_iff₀ hs).mpr (by rwa [mul_comm])
  obtain ⟨j,hj,hj'⟩ := exists_between h₁
  have h₂ : 0 < (p-σ*j)/22 := by linarith only [(lt_div_iff₀ hs).mp hj']
  have h₃ : 0 < (ν₀*k-(1-j*(γ₀+3)))/3 := by linarith only [H.drift_gap hj]
  have h₄ : 0 < (ν₀*k-q)/3 := by linarith
  obtain ⟨α,hα,hα'⟩ := exists_between (lt_min h₂ (lt_min h₃ h₄))
  simp only [lt_min_iff] at hα'
  obtain ⟨h₅,h₆,h₇⟩ := hα'
  exact ⟨j,α,H,hj,hα,hq,by linarith,by linarith,by linarith⟩

namespace Scales

variable {j : ℝ} (H : Scales γ₀ ν₀ σ k p q j α)
include H

theorem middle : σ*k+22*α < p := by
  linarith only [mul_lt_mul_of_pos_left H.refined H.law.positive,H.outer]

theorem p_pos : 0 < p := by
  linarith only [H.middle,H.positive,mul_pos H.law.positive H.law.exponent]

theorem q_pos : 0 < q := H.p_pos.trans H.ordered

theorem below : q < 1 := by
  have hh : ν₀*k < 1 := by
    linarith only [H.law.scale,mul_lt_mul_of_pos_right
      (show ν₀ < 1-σ by linarith [H.law.sum,H.law.soft.1]) H.law.exponent]
  linarith only [hh,H.negative,H.positive]

omit H in
theorem polynomial_bound (hM : 1 ≤ M) (hX : 0 < X) (hx : X ≤ M^α)
    (he : s+22*α ≤ p) : X^22 * M^s ≤ M^p := by
  have hm := zero_lt_one.trans_le hM
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hX.le hx 22)
    (show 0 ≤ M^s by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast hm.le,← Real.rpow_add hm]
  apply Real.rpow_le_rpow_of_exponent_le hM
  push_cast
  linarith

end Scales


end FengWangKac.Boltzmann.Continuation.Partial
