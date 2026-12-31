import FengWangKac.BoltzmannRenewalTail
import FengWangKac.BoltzmannRenewalCross

/-! # Right continuity in relative entropy at a rough initial density -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Renewal
open EntropySupport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Transport Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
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

variable {a₄ : ℝ → Velocity → ℝ} {J₀ : ℝ → ℝ}

variable {H₀ : Realization b γ f P₁ T u K L a₂ a₄ J₀} {W : Dynamics b γ}

variable {σ : ℕ → ℕ} {p₁ : Observable}
variable {g₁ g₂ : ℝ → Velocity → ℝ} {v₀ w₀ x₀ : Velocity}
variable {R₀ I₀ M₀ L₀ D₀ K₀ c₁ A₀ Q r₀ s₀ : ℝ}
open Fisher.Temporal JointEntropyPair Sharp LongTime
variable {H₁ F G A B₁ ρ d αθ ζ c₀ : ℝ} {e₀ : Event} {e : Direction}
variable {v₁ v₂ w₁ w₂ x₁ y₁ : Velocity}
variable {x₂ y₂ z₂ : State n} {V : Configuration n} {D₁ : Set (Configuration n)}
variable {F₂ G₂ H₂ : Configuration n → ℝ} {E₀ : Set Velocity}
variable {ℓ : ℝ} {ξ : Velocity → ℝ}
variable {q N x y z ξ₁ : ℝ}
variable {v₃ : ℝ → Velocity → ℝ}
open Continuation.Partial.Smoothing

def EntropyTrace (f : Velocity → ℝ) (T : ℝ) (g : ℝ → Velocity → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᵐ t ∂times T, t < δ →
    Integrable (fun v => g t v*log (g t v/f v)) ∧ velocityEntropy (g t) f ∈ Ico 0 ε

theorem entropy_trace (h : Equation b γ f T a₄) (W : Dynamics b γ) (ht : 0 ≤ T)
    (hf : Density f) (hp : PositiveDensity f) (hl : LongTime.Floor f d D)
    (hi : Integrable (fun v => ‖v‖^2*f v))
    (he : Integrable (fun v => f v*log (f v/EntropySupport.reference v)))
    (hG : ∀ᵐ t ∂times T, Gibbs f (a₄ t)) : EntropyTrace f T a₄ := by
  intro ε hε
  have hk := (floor_formula hl.amplitude D hf hi he).1
  obtain ⟨η,hη,hη'⟩ := lower_control hf (floor_meas hf d D) (floor_nn hl) hk hε
  obtain ⟨δ,hδ,hδ'⟩ := right_trace h W ht hf he hG η hη
  obtain ⟨J,hJ⟩ := h.admissible
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hJ.almost,hG,hδ',h.conserves W hf hi] with t h₁ h₂ h₃ h₄
  intro hsmall
  have hm := floor_compare hl.amplitude D hf h₁.density hi h₁.energy_integrable he h₂ h₄
  have hb := cross_bound hf hp hl h₁.density hm
  exact ⟨hb.integrable,Viscosity.entropy_nonneg h₁.density hp hb.integrable,
    hb.le.trans_lt (hη' _ h₁.density
      (cross_finite hf hp hl h₁.density hm.integrable) (h₃ hsmall))⟩

end Renewal
end FengWangKac.Boltzmann
