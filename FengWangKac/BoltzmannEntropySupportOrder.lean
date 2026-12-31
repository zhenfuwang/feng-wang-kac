import FengWangKac.BoltzmannTransportMomentChaos

/-! # Comparison of the Kac evolution with an arbitrary Gaussian threshold -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace EntropySupport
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

theorem evolution_order (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (ht : 0 ≤ t)
    (h : x₂ ≤ y₂) : evolution hn hb hγ t x₂ ≤ evolution hn hb hγ t y₂ := by
  refine le_of_tendsto_of_tendsto (strong_limit hn hb hγ ht x₂)
    (strong_limit hn hb hγ ht y₂) (Eventually.of_forall fun ε => ?_)
  exact Form.monotone_flow (particle_abs hn
    (cutoff_frequency hb hγ (radius ε).property.1 (radius ε).property.2)) ht h

theorem clip_state (hx : 0 ≤ x₂) (hy : 0 ≤ y₂) :
    ∃ z : State n, z ∈ Icc 0 y₂ ∧ z ≤ x₂ ∧
      ∀ᵐ V ∂volume, x₂ V-z V = max (x₂ V-y₂ V) 0 := by
  let z := x₂ - (Lp.posPart (x₂-y₂))
  have he : ∀ᵐ V ∂volume, x₂ V-z V = max (x₂ V-y₂ V) 0 := by
    filter_upwards [Lp.coeFn_sub x₂ (Lp.posPart (x₂-y₂)), Lp.coeFn_posPart (x₂-y₂),
      Lp.coeFn_sub x₂ y₂] with V h₁ h₂ h₃
    change x₂ V - (x₂ - (Lp.posPart (x₂-y₂)) : State n) V = _
    rw [h₁,Pi.sub_apply,h₂,h₃,Pi.sub_apply,sub_sub_cancel]
  refine ⟨z,⟨(Lp.coeFn_nonneg _).mp ?_,(Lp.coeFn_le _ _).mp ?_⟩,(Lp.coeFn_le _ _).mp ?_,he⟩
  · filter_upwards [he,(Lp.coeFn_nonneg _).mpr hx,(Lp.coeFn_nonneg _).mpr hy] with V hv hp hq
    simp only [Pi.zero_apply] at hp hq ⊢
    have hh := max_le (sub_le_self (x₂ V) hq) hp
    linarith
  · filter_upwards [he] with V hv
    linarith [le_max_left (x₂ V-y₂ V) 0]
  filter_upwards [he] with V hv
  linarith [le_max_right (x₂ V-y₂ V) 0]

theorem event_order (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (ht : 0 ≤ t)
    (hx : 0 ≤ x₂) (hy : 0 ≤ y₂) (hi : Integrable x₂)
    (he : Envelope y₂) (hu : Integrable (evolution hn hb hγ t x₂))
    (hm : (∫ V, evolution hn hb hγ t x₂ V) = ∫ V, x₂ V) (D : Set (Configuration n)) :
    (∫ V in D, evolution hn hb hγ t x₂ V) ≤
      (∫ V in D, y₂ V) + ∫ V, max (x₂ V - y₂ V) 0 := by
  obtain ⟨z,hz,hzx,hz'⟩ := clip_state hx hy
  have hp := he.evolution_mem hn hb hγ ht hz
  have hj := he.integrable_of_mem hp
  have hk := he.integrable_of_mem hz
  have hh := (evolution_conserves hn hb hγ ht z).mass hk hj hz.1 hp.1
  have hd := (Lp.coeFn_le _ _).mpr (evolution_order hn hb hγ ht hzx)
  have hl := integral_mono_measure (show volume.restrict D ≤ volume from Measure.restrict_le_self)
    (show 0 ≤ᵐ[volume] fun V => evolution hn hb hγ t x₂ V - evolution hn hb hγ t z V from
      hd.mono (fun V hv => sub_nonneg.mpr hv)) (hu.sub hj)
  have ha := integral_mono_ae (hj.integrableOn (s := D)) he.integrable.integrableOn
    (ae_restrict_of_ae ((Lp.coeFn_le _ _).mpr hp.2))
  rw [integral_sub hu hj,hm,hh,integral_sub hu.integrableOn hj.integrableOn] at hl
  rw [← integral_congr_ae hz',integral_sub hi hk]
  linarith

end EntropySupport
end FengWangKac.Boltzmann
