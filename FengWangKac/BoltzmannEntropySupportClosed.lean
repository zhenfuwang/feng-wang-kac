import FengWangKac.BoltzmannEntropySupportSelect

/-! # Closure of the entire family of Gibbs inequalities under path compactness -/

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

theorem Gibbs.closed {F : ℕ → Velocity → ℝ}
    (hG : ∀ n, Gibbs f (F n)) (hd : ∀ n, Density (F n))
    (hg : Density g) (hs : Tendsto (fun n => velocityL1 (F n) g) atTop (𝓝 0)) :
    Gibbs f g := by
  intro p
  have h : Tendsto (fun n => scalar p.ψ (F n)) atTop (𝓝 (scalar p.ψ g)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun n => p.M * velocityL1 (F n) g) (fun _ => dist_nonneg) (fun n => ?_) ?_
    · rw [dist_eq_norm]
      exact p.compare (hd n) hg
    · simpa only [mul_zero] using hs.const_mul p.M
  exact le_of_tendsto h (.of_forall (fun n => hG n p))

theorem legal_admissible (h : Selection b γ f P₁ T u K L a₂)
    (hg : ∀ n t, Gibbs f (a₂ n t).f)
    (W : Dynamics b γ) (hT : 0 ≤ T) (hL : 0 < L) (hP : CompleteList P₁) :
    ∃ a g J, Realization b γ f P₁ T u K L a g J ∧ ∀ᵐ t ∂times T, Gibbs f (g t) := by
  obtain ⟨σ,hσ,g,J,hg',ht⟩ := h.admissible_subsequence W hT hL hP
  refine ⟨_,g,J,⟨h.comp hσ,hg',ht⟩,?_⟩
  filter_upwards [ht,hg'.almost] with t hs hd
  exact Gibbs.closed (fun n => hg (σ n) t) (fun n => (a₂ (σ n) t).site.density)
    hd.density hs

end EntropySupport
end FengWangKac.Boltzmann
