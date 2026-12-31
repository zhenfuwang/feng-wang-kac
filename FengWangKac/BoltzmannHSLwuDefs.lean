import FengWangKac.BoltzmannHSLwtHierarchy

/-! # Random directing densities with a mean Fisher bound -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

/-- A random absolutely continuous probability measure directing a sequence
of particle laws. The mean squared bound is for one score of the directing
density, with no factor depending on the order of the hierarchy. -/
structure DeFinetti (U : ∀ k, Configuration k → ℝ) (I : ℝ) where
  μ : Measure (ℕ → Velocity)
  prob : IsProbabilityMeasure μ
  f : (ℕ → Velocity) → Velocity → ℝ
  joint : Measurable (Function.uncurry f)
  density : ∀ ω, Density (f ω)
  tensor : ∀ k, U k =ᵐ[volume] fun V => ∫ ω, tensorDensity (f ω) V ∂μ
  fisher : ∃ J : (ℕ → Velocity) → ℝ, Measurable J ∧
    Expected μ (fun ω => J ω ^ 2) (I^2) ∧
    ∀ᵐ ω ∂μ, 0 ≤ J ω ∧ ParticleFisherBound (tensorDensity (N := 1) (f ω)) (J ω)

attribute [instance] DeFinetti.prob

/-- The static inputs. Both arbitrary subsequential limits and viscosity tensor
powers provide these at each nonnegative time. -/
structure Consistent (U : ∀ k, Configuration k → ℝ) (I : ℝ) : Prop where
  law : ∀ k, FisherLaw (U k) I
  consistent : ∀ {k n} (ι : Fin k ↪ Fin n), HasMarginalDensity (U n) (U k) ι

theorem Hierarchy.static (hu : Hierarchy b γ f₀ I U) (ht : 0 ≤ t) :
    Consistent (fun k => U k t) I :=
  ⟨fun k => hu.law k t ht,fun ι => hu.consistent ι t ht⟩

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
