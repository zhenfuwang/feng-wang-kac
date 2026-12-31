import FengWangKac.BoltzmannRenewalChaos
import FengWangKac.BoltzmannOsgoodDecay

/-! # One-sided comparison at any time of entropy chaos -/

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

theorem factors_after (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : 0 ≤ s) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s)
    (ht : s ≤ t) (hc : ShortControl b γ u₀ s t) :
    Factors (particles hf.slice hb.folded hγ) u₀ t := by
  intro φ U hu
  have hz := chain hf.slice hb hν hγ hg hd
  obtain ⟨B⟩ := build_mixture (hu.hierarchy hz) (first_of_power hb hν)
    S.soft S.base (fun _ hc => hc.deFinetti)
  have he : mixtureGap B u₀ s = 0 := by
    apply (B.equivalence hl hs).mpr
    intro k
    exact (hu.tensor_of_point hz hs (version_density hl hs)
      ((CompactChaos.point_ae hl hs).mp hp)
      (fun _ hn => CompactChaos.finite hl hf hb.folded hγ hn hs) k).trans
        (tensor_ae (version_eq hl hs) _)
  exact B.factor hl (hs.trans ht) (B.agree hl hs ht hc he) 2

def Obstruction (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s : ℝ) : Prop :=
  ∀ t > s, ¬ ShortControl b γ u s t

theorem obstructed (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded hγ) u₀) :
    ∃ s > (0:ℝ), Obstruction b γ u₀ s ∧
      (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ r) ∧
      ¬ UniqueAfter b γ (version S σ) s := by
  obtain ⟨s,hs,hp,hh⟩ := first_loss hl hf hb hν hγ hg hd hn
  have hp' := hp s (right_mem_Icc.mpr hs.le)
  refine ⟨s,hs,?_,hp,?_⟩
  · intro t ht hc
    obtain ⟨T,hT,he⟩ := hh (t-s) (sub_pos.mpr ht)
    exact he (factors_after hl hf hb hν hγ hg hd hs.le hp'
      (le_add_of_nonneg_right hT.1.le)
      (hc.restrict (Ioc_subset_Ioc_right (show s+T ≤ t by linarith only [hT.2]))))
  rintro ⟨ε,hε,h⟩
  obtain ⟨T,hT,he⟩ := hh ε hε
  unfold Factors at he
  push_neg at he
  obtain ⟨φ,U,hu,hu'⟩ := he
  obtain ⟨g,he',hG,hg'⟩ := later_witness hl hf hb hν hγ hg hd hu hs.le hT.1 hp' hu'
  have W : Dynamics b γ := ⟨first_of_power hb hν,hγ,firstMoment hb hν⟩
  apply hg'
  filter_upwards [h T hT g (competitor hl W hs.le hT.1.le he' hG),
    ae_restrict_mem measurableSet_Ioc] with t ht ht'
  exact ht.trans (version_eq hl (add_nonneg hs.le ht'.1.le))

end Renewal
end FengWangKac.Boltzmann
