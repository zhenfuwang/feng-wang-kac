import FengWangKac.BoltzmannWeightedEndpointClosed

/-! # Finite covers inside prescribed open sets -/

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

open Continuation.Partial

def around (E : Set ℝ) (I : Finset E) (r : E → ℝ) :=
  ⋃ i ∈ I, Metric.ball i.1 (r i)

theorem finite_cover {E O : Set ℝ} (he : IsCompact E) (ho : IsOpen O)
    (h : E ⊆ O) (hε : 0 < ε) :
    ∃ (I : Finset E) (r : E → ℝ), (∀ i, r i ∈ Ioc (0:ℝ) ε) ∧
      E ⊆ around E I r ∧ around E I r ⊆ O := by
  classical
  have hh (i : E) := Metric.mem_nhds_iff.mp (ho.mem_nhds (h i.property))
  choose R hR hR' using hh
  let r := fun i => min (R i) ε
  have hr (i : E) : r i ∈ Ioc (0:ℝ) ε := ⟨lt_min (hR i) hε,min_le_right _ _⟩
  obtain ⟨I,hI⟩ := he.elim_finite_subcover (fun i : E => Metric.ball i.1 (r i))
    (fun _ => isOpen_ball) (fun t ht => mem_iUnion.mpr
      ⟨⟨t,ht⟩,mem_ball_self (hr _).1⟩)
  refine ⟨I,r,hr,hI,fun t ht => ?_⟩
  obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp ht
  exact hR' i (ball_subset_ball (min_le_left _ _) hi)

theorem around_open {E : Set ℝ} (I : Finset E) (r : E → ℝ) : IsOpen (around E I r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem ae_around {E : Set ℝ} (I : Finset E) (r : E → ℝ) (F : ℝ → Prop) :
    (∀ᵐ t ∂volume.restrict (around E I r), F t) ↔
      ∀ i ∈ I, ∀ᵐ t ∂volume.restrict (Metric.ball i.1 (r i)), F t := by
  constructor
  · exact fun ht i hi => ae_restrict_of_ae_restrict_of_subset (fun _ hx =>
      mem_iUnion₂.mpr ⟨i,hi,hx⟩) ht
  intro h
  have hh (i : I) : ∀ᵐ t ∂volume, t ∈ Metric.ball i.1.1 (r i.1) → F t :=
    (ae_restrict_iff' measurableSet_ball).mp (h _ i.property)
  apply (ae_restrict_iff' (around_open I r).measurableSet).mpr
  filter_upwards [ae_all_iff.mpr hh] with t ht
  intro h₀
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp h₀
  exact ht ⟨i,hi⟩ hi'

end Renewal
end FengWangKac.Boltzmann
