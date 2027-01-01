import FengWangKac.BoltzmannWindowUniform
import FengWangKac.BoltzmannWeightedRowBounded
import FengWangKac.BoltzmannRenewalSimultaneous

/-! # Renewal of uniform entropic chaos from any positive starting time -/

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

open CompactChaos.Window Continuation.Partial

theorem interval_of_factors (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : 0 < s) (ht : s < t) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s)
    (h : ∀ᵐ r ∂volume.restrict (Ioo s t), Factors (particles hf.slice hb.folded hγ) u₀ r) :
    Chaos (particles hf.slice hb.folded hγ) u₀ s t := by
  apply (iff_pair hl hf hb.folded hγ hs ht hp).mpr
  have hz := chain hf.slice hb hν hγ hg hd
  filter_upwards [h,ae_restrict_mem measurableSet_Ioo] with r he hr
  have h₀ := hs.le.trans hr.1.le
  refine hz.pair (datum_energy hf) h₀ (version_density hl h₀).mass ?_
  intro φ U hu
  exact (he φ U hu).trans (tensor_ae (version_eq hl h₀).symm _)

theorem interval_of_control (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : 0 < s) (ht : s < t) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s)
    (h : ShortControl b γ u₀ s t) :
    Chaos (particles hf.slice hb.folded hγ) u₀ s t := by
  apply interval_of_factors hl hf hb hν hγ hg hd hs ht hp
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact factors_after hl hf hb hν hγ hg hd hs.le hp hr.1.le
    (h.restrict (Ioc_subset_Ioc_right hr.2.le))

theorem regular_interval (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) (hrow : ν₀*(1-ν₀) < 2*(γ+3))
    (hs : 0 < s) (ht : s < t) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s)
    (h : Ico s t ⊆ smoothTimes u₀) :
    Chaos (particles hf.slice hb.folded hγ) u₀ s t := by
  apply interval_of_factors hl hf hb hν hγ hg hd hs ht hp
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have h₀ : Icc s r ⊆ smoothTimes u₀ := fun _ hu => h ⟨hu.1,hu.2.trans_lt hr.2⟩
  exact factors_after hl hf hb hν hγ hg hd hs.le hp hr.1.le
    (WeightedRow.compact_control hl hb hc hrow hs hr.1.le h₀)

theorem right_interval (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) (hrow : ν₀*(1-ν₀) < 2*(γ+3))
    (hs : 0 < s) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s)
    (hh : SliceBound.FiniteHeight (u₀ s)) :
    ∃ t > s, Chaos (particles hf.slice hb.folded hγ) u₀ s t := by
  obtain ⟨t,ht,h⟩ := WeightedRow.local_control hl hb hc hrow hs.le
    ((Superlevel.regular_height_iff hl hb hc.le hs).mpr hh)
  exact ⟨t,ht,interval_of_control hl hf hb hν hγ hg hd hs ht hp h⟩

end Renewal
end FengWangKac.Boltzmann
