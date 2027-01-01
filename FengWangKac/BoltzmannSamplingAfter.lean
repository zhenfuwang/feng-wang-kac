import FengWangKac.BoltzmannSamplingPropagate
import FengWangKac.BoltzmannSamplingTrace

/-! # Right samples determine all subsequent times -/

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
namespace Sampling
variable {O : Set ℝ} {V₀ : ℝ → Prop}

theorem latest {E : Set ℝ} (hc : IsClosed E) (hs : s ∈ E) (ht : s ≤ t) :
    ∃ r ∈ E, r ∈ Icc s t ∧ ∀ x ∈ Ioc r t, x ∉ E := by
  obtain ⟨r,hr,hm⟩ := (isCompact_Icc.inter_left hc).exists_isMaxOn
    (show (E ∩ Icc s t).Nonempty from ⟨s,hs,left_mem_Icc.mpr ht⟩)
      (continuous_id.continuousOn)
  exact ⟨r,hr.1,hr.2,fun x hx he => hx.1.not_ge
    (hm (show x ∈ E ∩ Icc s t from ⟨he,hr.2.1.trans hx.1.le,hx.2⟩))⟩

theorem trace (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ht : 0 ≤ t) (he : ∀ δ > (0:ℝ), ∃ r ∈ Ioc t (t+δ), Factors (particles hf.slice hb.folded hγ) u₀ r) :
    Factors (particles hf.slice hb.folded hγ) u₀ t := by
  intro φ U hu
  have hz := chain hf.slice hb hν hγ hg hd
  have hx := first_of_power hb hν
  refine (hu.hierarchy hz).right_samples (tensor_hierarchy hl hx) hx hγ ?_ ht
  intro δ hδ
  obtain ⟨r,hr,h⟩ := he δ hδ
  exact ⟨r,hr,h φ U hu⟩

theorem after (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (he : ∀ s ∈ singular u₀, ∀ δ > (0:ℝ), ∃ r ∈ Ioc s (s+δ), Factors (particles hf.slice hb.folded hγ) u₀ r)
    (hs : s ∈ singular u₀) (ht : s ≤ t) :
    Factors (particles hf.slice hb.folded hγ) u₀ t := by
  obtain ⟨r,hr,hr',hn⟩ := latest (WeightedEndpoint.singular_closed hl hb) hs ht
  rcases hr'.2.eq_or_lt with h|h
  · subst t
    exact trace hl hf hb hν hγ hg hd hr.1.le (he r hr)
  obtain ⟨z,⟨hz,hz'⟩,hp⟩ := he r (show r ∈ singular u₀ from hr) (t-r) (sub_pos.mpr h)
  have ha := hr.1.trans hz
  refine propagate hl hf hb hν hγ hg hd ha (by linarith only [hz']) ?_ hp
  intro x hx
  exact ⟨ha.trans_le hx.1,hn _ ⟨hz.trans_le hx.1,hx.2⟩⟩

end Sampling
end Renewal
end FengWangKac.Boltzmann
