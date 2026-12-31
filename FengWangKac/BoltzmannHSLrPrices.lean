import FengWangKac.BoltzmannHSLrFlux

/-! # The integrated collision equation and absolute variation bounds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


/-- A conservative weak solution which satisfies the absolutely convergent
collision equation in the integrated sense. Test weights may be arbitrary
nonnegative functions of cubic norm at most one. -/
structure StrongInput (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  solution : FisherSolution b γ f u
  flux_bound : ∀ ⦃t⦄, 0 ≤ t →
    Expected (full b γ).law (fun x => |difference (u t) x|) (fluxPrice b γ f)
  dual : ∀ ⦃t⦄, 0 ≤ t → ∀ ⦃g⦄, Fisher.Temporal.Dual.Admissible g →
    Expected (full b γ).law (fun x => |difference (u t) x| * g (before x).1) (dualPrice b γ f)
  mild : ∀ ⦃t⦄, 0 ≤ t →
    u t =ᵐ[volume] fun v => f v + ∫ r in Ioc 0 t, flux b γ (u r) v

theorem StrongInput.difference_integrable (h : StrongInput b γ f u) (ht : 0 ≤ t) :
    Integrable (difference (u t)) (full b γ).law :=
  (h.flux_bound ht).integrable.mono' (difference_meas
    (h.solution.density t ht).measurable).aestronglyMeasurable (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)

end Continuation.Viscosity
end FengWangKac.Boltzmann
