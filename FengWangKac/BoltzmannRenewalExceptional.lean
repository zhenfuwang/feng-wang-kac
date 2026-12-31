import FengWangKac.BoltzmannRenewalSingular
import FengWangKac.BoltzmannHSUrRegularity

/-! # A compact null set of possible obstructions to entropic chaos -/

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

/-- Any failure of chaos produces a positive singular time at which every
short interval fails the weak peak test and admits a competing solution. -/
theorem exceptional (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hr : ν₀ < 2*(γ+3)) (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) :
    let E := Continuation.Partial.singular u₀
    IsCompact E ∧ volume E = 0 ∧ dimH E ≤ ENNReal.ofReal ((-2-γ-ν₀)/ν₀) ∧
      ((¬ UniformChaos (particles hf.slice hb.folded hγ) u₀) →
        ∃ s ∈ E, (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ r) ∧
          (¬ WeakPeakAt (-γ-2) u₀ s) ∧ ∀ ε > (0:ℝ),
            ∃ T ∈ Ioo 0 ε, ∃ g, Competitor b γ (version S σ s) T g ∧
              ¬ (∀ᵐ t ∂times T, g t =ᵐ[volume] version S σ (s+t))) := by
  obtain ⟨α,κ,H⟩ := Continuation.Partial.Balance.make hγ hc he
  obtain ⟨hk,hn,hD⟩ := Continuation.Partial.singular_bounds H hb hl
  refine ⟨hk,hn,?_,fun h => ?_⟩
  · rw [show -2-γ-ν₀ = α by linarith only [H.sum]]
    exact hD
  obtain ⟨s,hs,hw,hp,hu⟩ := critical_peak hl hf hb hν hγ hg hd
    (by linarith only [hc,hb.exponent.1]) hr h
  refine ⟨s,hs,hp,hw,fun ε hε => ?_⟩
  by_contra hh
  apply hu
  exact ⟨ε,hε,fun T ht g h' => by_contra fun h'' => hh ⟨T,ht,g,h',h''⟩⟩

end Renewal
end FengWangKac.Boltzmann
