import FengWangKac.BoltzmannRenewalWindow
import FengWangKac.BoltzmannWeightedEndpointRegular
import FengWangKac.BoltzmannSuperlevelTemporal

/-! # Concentration at the first possible loss of uniform entropic chaos -/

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

theorem concentrated (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) (hr : ν₀*(1-ν₀) < 2*(γ+3))
    (hn : ¬ UniformChaos (particles hf.slice hb.folded hγ) u₀) :
    ∃ s ∈ singular u₀, (¬ RightPeak.FiniteOnRight (-γ-2) u₀ s) ∧
      (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ r) ∧
      (∀ a ∈ Ioo 0 s, CompactChaos.Window.Chaos (particles hf.slice hb.folded hγ) u₀ a s) ∧
      ∀ (P : Scheme b γ f) (φ : ℕ → ℕ), P.Limit φ u₀ → Breakdown P φ s := by
  obtain ⟨s,hs,hp,hh,h⟩ := simultaneous hl hf hb hν hγ hg hd hn
  have hu : ¬ LocallyBounded u₀ s := by
    intro hb'
    obtain ⟨t,ht,he⟩ := WeightedRow.local_control hl hb hc hr hs.le hb'
    obtain ⟨T,hT,hf'⟩ := hh (t-s) (sub_pos.mpr ht)
    exact hf' (factors_after hl hf hb hν hγ hg hd hs.le (hp _ (right_mem_Icc.mpr hs.le))
      (le_add_of_nonneg_right hT.1.le)
      (he.restrict (Ioc_subset_Ioc_right (by linarith only [hT.2] : s+T ≤ t))))
  refine ⟨s,⟨hs,hu⟩,fun h' => hu ((Superlevel.regular_def hs).mp
    ((Superlevel.finite_at hl hb hc hs).mp h')),hp,?_,h⟩
  intro r hx
  refine CompactChaos.Window.of_ae hl hf hb.folded hγ hx.1 hx.2 (hp _ ⟨hx.1.le,hx.2.le⟩) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
  exact hp _ ⟨(hx.1.trans ha.1).le,ha.2.le⟩

theorem chaos_of_singular (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) (hr : ν₀*(1-ν₀) < 2*(γ+3))
    (h : ∀ s ∈ singular u₀, UniqueAfter b γ (version S σ) s) :
    UniformChaos (particles hf.slice hb.folded hγ) u₀ := by
  by_contra hn
  obtain ⟨s,hs,_,_,_,he⟩ := concentrated hl hf hb hν hγ hg hd hc hr hn
  exact (he S σ hl).competing (h s hs)

theorem endpoint_chaos (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (he : γ+2*ν₀ = -2) (hr : ν₀*(1-ν₀) < 2*(γ+3)) :
    IsClosed (singular u₀) ∧ volume (singular u₀) = 0 ∧
      ((∀ s ∈ singular u₀, UniqueAfter b γ (version S σ) s) →
        UniformChaos (particles hf.slice hb.folded hγ) u₀) := by
  have hc : γ+ν₀ < -2 := by linarith only [he,hb.exponent.1]
  exact ⟨WeightedEndpoint.singular_closed hl hb,WeightedEndpoint.singular_null hl hb he,
    chaos_of_singular hl hf hb hν hγ hg hd hc hr⟩

end Renewal
end FengWangKac.Boltzmann
