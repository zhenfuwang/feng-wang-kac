import FengWangKac.BoltzmannHSUbcRigid

/-! # Initial vanishing and all-time tensor rigidity in the mixed comparison -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}

theorem Mixture.initial (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u) :
    mixtureGap A₀ u 0 = 0 := by
  refine total_zero_of_tensor (A₀.mix 0) (H.density 0 le_rfl) ?_
  simp only [TwoMoments,H.initial,max_self]
  exact ⟨A₀.hier.initial 1,A₀.hier.initial 2⟩

theorem Mixture.factor (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (ht : 0 ≤ t) (hz : mixtureGap A₀ u t = 0) (k : ℕ) :
    U₀ k t =ᵐ[volume] tensorDensity (u t) := by
  have he := tensor_of_total_zero (A₀.mix t) (H.density t ht) hz k
  rwa [max_eq_right ht] at he

theorem Mixture.equivalence (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (ht : 0 ≤ t) :
    mixtureGap A₀ u t = 0 ↔ ∀ k, U₀ k t =ᵐ[volume] tensorDensity (u t) := by
  refine ⟨fun hz => A₀.factor H ht hz,fun he => ?_⟩
  refine total_zero_of_tensor (A₀.mix t) (H.density t ht) ?_
  simp only [TwoMoments,max_eq_right ht]
  exact ⟨he 1,he 2⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
