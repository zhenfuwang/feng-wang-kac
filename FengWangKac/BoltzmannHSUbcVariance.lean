import FengWangKac.BoltzmannHSUbbIntegral
import FengWangKac.BoltzmannHSLpIdentification

/-! # Rigidity of the first and second tensor moments under de Finetti mixing -/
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

theorem unit_variance [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hi : Integrable X μ) (hj : Integrable (fun ξ => X ξ ^ 2) μ)
    (h₁ : (∫ ξ, X ξ ∂μ) = x) (h₂ : (∫ ξ, X ξ ^ 2 ∂μ) = x^2) :
    ∀ᵐ ξ ∂μ, X ξ = x := by
  let Y (ξ : Ω) := X ξ ^ 2 - (2*x) * X ξ + x^2
  have hy : Integrable Y μ :=
    (hj.sub' (hi.const_mul (2*x))).add'' (integrable_const _)
  have he : (∫ ξ, Y ξ ∂μ) = 0 := by
    rw [show Y = fun ξ => X ξ ^ 2 - (2*x) * X ξ + x^2 from rfl,
      integral_add (hj.sub' (hi.const_mul _)) (integrable_const _),
      integral_sub hj (hi.const_mul _),integral_const_mul,h₁,h₂]
    simp
    ring
  have hp (ξ : Ω) : Y ξ = (X ξ-x)^2 := by unfold Y; ring
  have hn (ξ : Ω) : 0 ≤ Y ξ := (sq_nonneg _).trans_eq (hp ξ).symm
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hy).mp he] with ξ hξ
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((hp _).symm.trans hξ))

theorem scalar_moment (Λ₀ : DeFinetti Y I) (hf : Density f)
    (hp : SmoothProbe ψ K L) (he : Y k =ᵐ[volume] tensorDensity f) :
    (∫ ξ, scalar ψ (Λ₀.f ξ)^k ∂Λ₀.μ) = scalar ψ f ^ k := by
  have hi := (tensorDensity_integrable hf.integrable).congr he.symm
  exact (hp.average_monomial Λ₀ k hi).trans
    ((expect_congr he _).trans (tensor_test ψ f k))

def TwoMoments (Y : ∀ k, Configuration k → ℝ) (f : Velocity → ℝ) : Prop :=
  Y 1 =ᵐ[volume] tensorDensity f ∧ Y 2 =ᵐ[volume] tensorDensity f

theorem scalar_rigid (Λ₀ : DeFinetti Y I) (hf : Density f)
    (hp : SmoothProbe ψ K L) (he : TwoMoments Y f) :
    ∀ᵐ ξ ∂Λ₀.μ, scalar ψ (Λ₀.f ξ) = scalar ψ f := by
  refine unit_variance (hp.average_int Λ₀ continuous_id)
    (hp.average_int Λ₀ (continuous_id.pow 2)) ?_ (scalar_moment Λ₀ hf hp he.2)
  simpa only [pow_one] using scalar_moment Λ₀ hf hp he.1

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
