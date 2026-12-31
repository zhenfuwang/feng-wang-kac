import FengWangKac.BoltzmannRenewalApproximation

/-! # The entropy sublevel gives a strong initial trace from one continuous observation -/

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

theorem near_probe (hf : Density f)
    (hi : Integrable (fun v => f v*log (f v/EntropySupport.reference v)))
    (he : 0 < ε) : ∃ p : Observable, ∃ δ > (0:ℝ), ∀ g, Density g → Gibbs f g →
      |scalar p.ψ g - scalar p.ψ f| < δ → velocityL1 g f < ε := by
  let δ := ε^2/32
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨p,hp⟩ := approximate_entropy hf hd
  refine ⟨p,δ,hd,fun g hg hG hh => ?_⟩
  have hs := (tilt_positive p).integrable
  have ht : velocityL1 g f ≤ velocityL1 g (tiltDensity p) + velocityL1 f (tiltDensity p) := by
    rw [← Viscosity.dist_embed hg.integrable hf.integrable,
      ← Viscosity.dist_embed hg.integrable hs,← Viscosity.dist_embed hf.integrable hs]
    exact dist_triangle_right _ _ _
  have h' := hG.entropy hg
  have hu : EntropySupport.initialCost g ≤ EntropySupport.initialCost f := h'.le
  have h₁ : velocityL1 g (tiltDensity p) < ε/2 := by
    refine (tilt_distance hg h'.integrable p).trans_lt ?_
    refine (Real.sqrt_lt' (by positivity : 0 < ε/2)).mpr ?_
    unfold δ at hp hh
    linarith only [hp,(abs_lt.mp hh).1,hu,sq_pos_of_pos he]
  have h₂ : velocityL1 f (tiltDensity p) < ε/2 := by
    refine (tilt_distance hf hi p).trans_lt ?_
    refine (Real.sqrt_lt' (by positivity : 0 < ε/2)).mpr ?_
    unfold δ at hp
    linarith only [hp,sq_pos_of_pos he]
  linarith only [ht,h₁,h₂]

def RightTrace (f : Velocity → ℝ) (T : ℝ) (g : ℝ → Velocity → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᵐ t ∂times T, t < δ → velocityL1 (g t) f < ε

theorem right_trace (h : Equation b γ f T a₄) (W : Dynamics b γ) (ht : 0 ≤ T)
    (hf : Density f) (hi : Integrable (fun v => f v*log (f v/EntropySupport.reference v)))
    (hG : ∀ᵐ t ∂times T, Gibbs f (a₄ t)) : RightTrace f T a₄ := by
  intro ε hε
  obtain ⟨p,η,hη,hp⟩ := near_probe hf hi hε
  have hc := continuous_primitive h W p ht 0 (left_mem_Icc.mpr ht)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp hc η hη
  obtain ⟨J,hJ⟩ := h.admissible
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h.weak,hJ.almost,hG,ae_restrict_mem measurableSet_Ioc] with t hw hh hg ht'
  intro hl
  refine hp _ hh.density hg ?_
  have h₁ := hd ⟨ht'.1.le,ht'.2⟩ (by rwa [Real.dist_eq,sub_zero,abs_of_pos ht'.1])
  rw [hw p]
  have he : Transport.primitive b γ f a₄ p.ψ 0 = scalar p.ψ f := by
    simp [Transport.primitive]
  rwa [Real.dist_eq,he] at h₁

end Renewal
end FengWangKac.Boltzmann
