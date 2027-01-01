import FengWangKac.BoltzmannSamplingAfter

/-! # Sporadic right samples characterize time-uniform entropic chaos -/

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

theorem weak_of_factors (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : 0 ≤ s) (he : Factors (particles hf.slice hb.folded hγ) u₀ s) :
    WeakPairConvergence (particles hf.slice hb.folded hγ) u₀ s := by
  have hz := chain hf.slice hb hν hγ hg hd
  exact (hz.pair (datum_energy hf) hs (hl.density _ hs).mass he).weak

theorem at_time (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : UniformChaos (particles hf.slice hb.folded hγ) u₀) (ht : 0 ≤ t) :
    WeakPairConvergence (particles hf.slice hb.folded hγ) u₀ t :=
  weak_of_factors hl hf hb hν hγ hg hd ht
    (point_factors hl hf hb hν hγ hg hd ht (CompactChaos.point hc ht))

/-- No convergence on a whole time interval is required. It suffices to
find individual times arbitrarily close on the right of each singularity. -/
theorem iff_samples (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    UniformChaos (particles hf.slice hb.folded hγ) u₀ ↔
      ∀ s ∈ singular u₀, ∀ δ > (0:ℝ), ∃ r ∈ Ioc s (s+δ),
        WeakPairConvergence (particles hf.slice hb.folded hγ) u₀ r := by
  constructor
  · intro hc s hs δ hδ
    exact ⟨s+δ,right_mem_Ioc.mpr (lt_add_of_pos_right _ hδ),
      at_time hl hf hb hν hγ hg hd hc (add_pos hs.1 hδ).le⟩
  intro he
  have h (s) (hs : s ∈ singular u₀) (δ : ℝ) (hδ : 0 < δ) :
      ∃ r ∈ Ioc s (s+δ), Factors (particles hf.slice hb.folded hγ) u₀ r := by
    obtain ⟨r,hr,hp⟩ := he s hs δ hδ
    exact ⟨r,hr,weak_factors hl hf hb hν hγ hg hd (hs.1.trans hr.1).le hp⟩
  apply (iff_right_test hl hf hb hν hγ hg hd).mpr
  intro s hs
  refine ⟨s+1,lt_add_one _,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact weak_of_factors hl hf hb hν hγ hg hd (hs.1.trans ht.1).le
    (after hl hf hb hν hγ hg hd h hs ht.1.le)

theorem failure_interval (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded hγ) u₀) :
    ∃ s ∈ singular u₀, ∃ δ > (0:ℝ), ∀ t ∈ Ioc s (s+δ),
      ¬ WeakPairConvergence (particles hf.slice hb.folded hγ) u₀ t := by
  rw [iff_samples hl hf hb hν hγ hg hd] at hn
  push Not at hn
  exact hn

end Sampling
end Renewal
end FengWangKac.Boltzmann
