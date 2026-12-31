import FengWangKac.BoltzmannRenewalBoundary

/-! # One-sided local uniqueness beyond time zero suffices for uniform entropic chaos -/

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

def UniqueAfter (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s : ℝ) : Prop :=
  ∃ ε > (0:ℝ), ∀ T ∈ Ioo (0:ℝ) ε, ∀ g, Competitor b γ (u s) T g →
    ∀ᵐ t ∂times T, g t =ᵐ[volume] u (s+t)

theorem branching (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded hγ) u₀) :
    ∃ s > (0:ℝ), (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ r) ∧
      ∀ ε > (0:ℝ), ∃ T ∈ Ioo 0 ε, ∃ g, Competitor b γ (version S σ s) T g ∧
        ¬ (∀ᵐ t ∂times T, g t =ᵐ[volume] version S σ (s+t)) := by
  obtain ⟨s,hs,hp,hh⟩ := first_loss hl hf hb hν hγ hg hd hn
  refine ⟨s,hs,hp,fun ε hε => ?_⟩
  obtain ⟨T,hT,he⟩ := hh ε hε
  unfold Factors at he
  push_neg at he
  obtain ⟨φ,U,hu,hu'⟩ := he
  obtain ⟨g,he',hG,hg'⟩ := later_witness hl hf hb hν hγ hg hd hu hs.le hT.1
    (hp s (right_mem_Icc.mpr hs.le)) hu'
  have W : Dynamics b γ := ⟨first_of_power hb hν,hγ,firstMoment hb hν⟩
  refine ⟨T,hT,g,competitor hl W hs.le hT.1.le he' hG,fun h => hg' ?_⟩
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  exact ht.trans (version_eq hl (add_nonneg hs.le ht'.1.le))

theorem chaos_of_local (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (he : ∀ s > 0, UniqueAfter b γ (version S σ) s) :
    UniformChaos (particles hf.slice hb.folded hγ) u₀ := by
  by_contra hn
  obtain ⟨s,hs,_,hh⟩ := branching hl hf hb hν hγ hg hd hn
  obtain ⟨ε,hε,hu⟩ := he s hs
  obtain ⟨T,hT,g,hg',hn'⟩ := hh ε hε
  exact hn' (hu T hT g hg')

end Renewal
end FengWangKac.Boltzmann
