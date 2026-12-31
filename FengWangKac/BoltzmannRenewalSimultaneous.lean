import FengWangKac.BoltzmannRenewalBurst

/-! # Simultaneous tests at the first possible loss of chaos -/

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

open Decay HigherOrder HigherOrder.Spacetime
open Continuation.Partial
open scoped ContDiff

/-- These obstructions must all occur at the same positive time. -/
structure Breakdown (S : Scheme b γ f) (σ : ℕ → ℕ) (s : ℝ) : Prop where
  burst : Burst (S.path ∘ σ) s
  gradient : ¬ MildGradient γ (version S σ) s
  comparison : Obstruction b γ (version S σ) s
  competing : ¬ UniqueAfter b γ (version S σ) s

theorem simultaneous (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded hγ) u₀) :
    ∃ s > (0:ℝ),
      (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ r) ∧
      (∀ ε > (0:ℝ), ∃ T ∈ Ioo 0 ε, ¬ Factors (particles hf.slice hb.folded hγ) u₀ (s+T)) ∧
      ∀ (P : Scheme b γ f) (φ : ℕ → ℕ), P.Limit φ u₀ → Breakdown P φ s := by
  obtain ⟨s,hs,hp,hh⟩ := first_loss hl hf hb hν hγ hg hd hn
  have hp' := hp s (right_mem_Icc.mpr hs.le)
  exact ⟨s,hs,hp,hh,fun _ _ he =>
    ⟨burst_at_loss he hf hb hν hγ hg hd hs.le hp' hh hs,
     no_mild_gradient he hf hb hν hγ hg hd hs.le hp' hh,
     no_comparison he hf hb hν hγ hg hd hs.le hp' hh,
     different_after he hf hb hν hγ hg hd hs.le hp' hh⟩⟩

theorem chaos_of_bursts (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (he : ∀ s > 0, Burst (S.path ∘ σ) s → (¬ MildGradient γ (version S σ) s) →
      UniqueAfter b γ (version S σ) s) :
    UniformChaos (particles hf.slice hb.folded hγ) u₀ := by
  by_contra hn
  obtain ⟨s,hs,_,_,hh⟩ := simultaneous hl hf hb hν hγ hg hd hn
  have ho := hh S σ hl
  exact ho.competing (he s hs ho.burst ho.gradient)

/-- No additional inequality between the angular and kinetic exponents
is needed to localize failure in the intermediate supercritical range. -/
theorem exceptional_general (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) :
    let E := singular u₀
    IsCompact E ∧ volume E = 0 ∧ dimH E ≤ ENNReal.ofReal ((-2-γ-ν₀)/ν₀) ∧
      ((¬ UniformChaos (particles hf.slice hb.folded hγ) u₀) →
        ∃ s ∈ E, (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ r) ∧
          ∀ (P : Scheme b γ f) (φ : ℕ → ℕ), P.Limit φ u₀ → Breakdown P φ s) := by
  obtain ⟨α,κ,H⟩ := Continuation.Partial.Balance.make hγ hc he
  obtain ⟨hk,hn,hD⟩ := singular_bounds H hb hl
  refine ⟨hk,hn,?_,fun h => ?_⟩
  · rw [show -2-γ-ν₀ = α by linarith only [H.sum]]
    exact hD
  obtain ⟨s,hs,hp,_,hB⟩ := simultaneous hl hf hb hν hγ hg hd h
  exact ⟨s,by rw [singular_eq H hb hl]; exact ⟨hs,(hB S σ hl).burst⟩,hp,hB⟩

end Renewal
end FengWangKac.Boltzmann
