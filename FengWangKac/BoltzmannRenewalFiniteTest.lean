import FengWangKac.BoltzmannRenewalCover
import FengWangKac.BoltzmannRenewalNeighborhood

/-! # Testing uniform entropic chaos on finitely many intervals near the exceptional set -/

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

open Continuation.Partial PairLimit
variable {δ₀ : ℝ≥0∞}

/-- The finite list of testing intervals can be chosen before checking narrow
convergence. Their union can be as close in measure to the singular set as desired. -/
theorem finite_test (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2)
    (hε : 0 < ε) (hδ : volume (singular u₀) < δ₀) :
    ∃ (I : Finset (singular u₀)) (r : singular u₀ → ℝ),
      (∀ i, r i ∈ Ioc (0:ℝ) ε) ∧ singular u₀ ⊆ around (singular u₀) I r ∧
      around (singular u₀) I r ⊆ Ioi 0 ∧ volume (around (singular u₀) I r) < δ₀ ∧
      (UniformChaos (particles hf.slice hb.folded hγ) u₀ ↔
        ∀ i ∈ I, ∀ᵐ t ∂volume.restrict (Metric.ball i.1 (r i)),
          WeakPairConvergence (particles hf.slice hb.folded hγ) u₀ t) := by
  obtain ⟨O,he,ho,hm⟩ := Set.exists_isOpen_lt_of_lt _ _ hδ
  have hh : singular u₀ ⊆ O ∩ Ioi 0 := fun _ ht => ⟨he ht,ht.1⟩
  obtain ⟨I,r,hr,hi,hs⟩ := finite_cover (TailRegularity.compact hl hb hc.le)
    (ho.inter isOpen_Ioi) hh hε
  have hp := hs.trans inter_subset_right
  refine ⟨I,r,hr,hi,hp,(measure_mono (hs.trans inter_subset_left)).trans_lt hm,?_⟩
  exact (iff_neighborhood hl hf hb hν hγ hg hd (around_open _ _) hp hi).trans
    (ae_around I r _)

/-- Up to and including the line γ + 2ν = −2 the entire time test can be
confined to finitely many intervals of arbitrarily small total union measure. -/
theorem small_test (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2)
    (he : -2 ≤ γ+2*ν₀) (hε : 0 < ε) (hδ : 0 < δ₀) :
    ∃ (I : Finset (singular u₀)) (r : singular u₀ → ℝ),
      (∀ i, r i ∈ Ioc (0:ℝ) ε) ∧ singular u₀ ⊆ around (singular u₀) I r ∧
      around (singular u₀) I r ⊆ Ioi 0 ∧ volume (around (singular u₀) I r) < δ₀ ∧
      (UniformChaos (particles hf.slice hb.folded hγ) u₀ ↔
        ∀ i ∈ I, ∀ᵐ t ∂volume.restrict (Metric.ball i.1 (r i)),
          WeakPairConvergence (particles hf.slice hb.folded hγ) u₀ t) :=
  finite_test hl hf hb hν hγ hg hd hc hε
    ((WeightedEndpoint.null_through_endpoint hl hb hc he).trans_lt hδ)

end Renewal
end FengWangKac.Boltzmann
