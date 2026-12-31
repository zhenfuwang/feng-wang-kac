import FengWangKac.BoltzmannEntropySupportPartition
import FengWangKac.BoltzmannEntropySupportEvent

/-! # Empirical deviations above the Gibbs threshold, uniformly over all times -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace EntropySupport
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

def remainder (f : Velocity → ℝ) (δ : ℝ) (n : ℕ) :=
  exp (-(n:ℝ)*δ) + (spread f/δ^2)/(n:ℝ)

theorem deviation (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hn : 2 ≤ n) (ht : 0 ≤ t) (hd : 0 < δ) (p : Observable) :
    (∫ V in high f p δ n, particles hf hb hγ n t V) ≤ remainder f δ n :=
  (event_bound hf hb hγ hn ht hd (high f p δ n)).trans
    (add_le_add (high_gaussian f p δ n) le_rfl)

theorem remainder_limit (f : Velocity → ℝ) (hd : 0 < δ) :
    Tendsto (remainder f δ) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => exp (-(n:ℝ)*δ)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hd))
  simpa only [zero_add] using he.add
    (tendsto_const_nhds.div_atTop (a := spread f/δ^2) tendsto_natCast_atTop_atTop)

end EntropySupport
end FengWangKac.Boltzmann
