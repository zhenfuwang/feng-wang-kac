import FengWangKac.BoltzmannRenewalWeakGradient

/-! # The obstruction is shared by all viscosity approximations of the same path -/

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

theorem refine_limit (hl : S.Limit σ u₀) (hφ : StrictMono φ) :
    S.Limit (σ ∘ φ) u₀ := by
  refine ⟨hl.strict.comp hφ,hl.initial,hl.joint,hl.density,?_,?_⟩
  · intro t ht
    exact (hl.pointwise t ht).mono fun _ hv => hv.comp hφ.tendsto_atTop
  exact fun _ ht => (hl.strong _ ht).comp hφ.tendsto_atTop

theorem no_comparison (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : 0 ≤ s) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s)
    (hh : ∀ ε > (0:ℝ), ∃ T ∈ Ioo 0 ε,
      ¬ Factors (particles hf.slice hb.folded hγ) u₀ (s+T)) :
    Obstruction b γ (version S σ) s := by
  intro t ht hc
  obtain ⟨T,hT,he⟩ := hh (t-s) (sub_pos.mpr ht)
  have hp' := (CompactChaos.point_ae hl hs).mp hp
  have hr : s ≤ s+T := le_add_of_nonneg_right hT.1.le
  have hz := factors_after (version_limit hl) hf hb hν hγ hg hd hs hp' hr
    (hc.restrict (Ioc_subset_Ioc_right (show s+T ≤ t by linarith only [hT.2])))
  apply he
  intro φ U hu
  exact (hz φ U hu).trans (tensor_ae (version_eq hl (hs.trans hr)) _)

theorem different_after (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : 0 ≤ s) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s)
    (hh : ∀ ε > (0:ℝ), ∃ T ∈ Ioo 0 ε,
      ¬ Factors (particles hf.slice hb.folded hγ) u₀ (s+T)) :
    ¬ UniqueAfter b γ (version S σ) s := by
  rintro ⟨ε,hε,h⟩
  obtain ⟨T,hT,he⟩ := hh ε hε
  unfold Factors at he
  push_neg at he
  obtain ⟨φ,U,hu,hu'⟩ := he
  obtain ⟨g,he',hG,hg'⟩ := later_witness hl hf hb hν hγ hg hd hu hs hT.1 hp hu'
  have W : Dynamics b γ := ⟨first_of_power hb hν,hγ,firstMoment hb hν⟩
  apply hg'
  filter_upwards [h T hT g (competitor hl W hs hT.1.le he' hG),
    ae_restrict_mem measurableSet_Ioc] with t ht ht'
  exact ht.trans (version_eq hl (add_nonneg hs ht'.1.le))

end Renewal
end FengWangKac.Boltzmann
