import FengWangKac.BoltzmannContinuationCollision

/-! # Absorption of the singular loss cost at large density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}

theorem absorption (hα : α < ν₀) (hc : 0 < c) (K : ℝ) :
    ∀ᶠ M : ℝ in atTop, K*M^α ≤ c*M^ν₀ := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hα)).const_mul_atTop hc
  filter_upwards [ht.eventually (eventually_ge_atTop K),eventually_gt_atTop (0:ℝ)] with M hM hp
  have hh := mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hp.le α)
  rwa [mul_assoc,← Real.rpow_add hp,sub_add_cancel] at hh

theorem threshold (E : Scales γ ν₀) (b : Angular) (hl : 0 < l)
    (hR : 0 < R) (hU : 0 < U) (K' : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ M ≥ m, 2*(U/M) ≤ π/2 ∧
      4*b.betaTwo*localCost E.κ K'*M^E.α ≤ bandCost l U ν₀ * damping R * M^ν₀ := by
  have hi := absorption E.exponent.2
    (mul_pos (bandCost_pos hl hU ν₀) (damping_pos hR)) (4*b.betaTwo*localCost E.κ K')
  obtain ⟨m,hm⟩ := eventually_atTop.1 hi
  refine ⟨max m (4*U/π),lt_max_of_lt_right (by positivity),?_⟩
  intro M hM
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hM
  have hp : 0 < M := lt_of_lt_of_le (by positivity) h₂
  refine ⟨?_,hm M h₁⟩
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [(div_le_iff₀ pi_pos).mp h₂]

theorem absorb_peak (hM : 0 < M) (hX : 0 < X) (hd : 0 ≤ d)
    (ha : 4*d*K*M^α ≤ c*r*M^ν₀) (hb : Y ≤ 1 + K*M^α/X)
    (he : 2*y₀ ≤ 4*(M*Y)*d - (c*M^ν₀)*(r*M/X)) : y₀ ≤ (2*d)*M := by
  have hi := mul_le_mul_of_nonneg_right ha (div_nonneg hM.le hX.le)
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*M*d by positivity)
  simp only [div_eq_mul_inv] at hi hh he
  linarith only [hi,hh,he]

end Continuation

end FengWangKac.Boltzmann
