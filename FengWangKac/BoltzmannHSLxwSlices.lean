import FengWangKac.BoltzmannHSLxwLimits

/-! # Total variation convergence on almost all slices of a common selection -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

variable {a₁ : ℝ → Control} {P₁ : ℕ → Observable}
variable {a₂ : ℕ → ℝ → Control} {W₀ : Dynamics b γ}

variable {μ : Measure Ω} {A₂ : ℕ → Ω → ℝ}
open TopologicalSpace Metric

variable {A : ℕ → Control}
variable {a₃ : ℝ → Control}

theorem time_slices {Y : ℝ × Velocity → ℝ}
    (ha : ∀ n, Steps (a₂ n)) (hY : Integrable Y (cylinder T))
    (ht : Tendsto (fun n => ∫ z, ‖phase (a₂ n) z - Y z‖ ∂cylinder T) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ t ∂times T,
      Tendsto (fun n => velocityL1 (a₂ (φ n) t).f (fun v => Y (t,v))) atTop (𝓝 0) := by
  have hh := extract_sections (μ := times T)
    (S₁ := fun n t => (a₂ n t).f) (R₁ := fun t v => Y (t,v))
    (fun n => (ha n).phase_int _) hY
  exact hh (by simpa only [Real.norm_eq_abs] using ht)

end Transport
end FengWangKac.Boltzmann
