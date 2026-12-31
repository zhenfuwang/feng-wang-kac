import FengWangKac.BoltzmannRenewalPrefix

/-! # Conservative competitors with all moments and both strong right traces -/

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

theorem slice_moments (hl : S.Limit φ u₀) (hs : 0 ≤ s) (n : ℕ) :
    ∃ M, EvenMoment (u₀ s) (n+1) M := by
  obtain ⟨K,_,hh⟩ := hl.moment (2*(n+1)) (by positivity)
  have hd := hl.density _ hs
  have hm := hd.measurable
  have he := hh s hs
  refine ⟨K,he.mono (by fun_prop)
    (fun v => mul_nonneg (pow_nonneg (sq_nonneg _) _) (hd.nonneg v)) ?_⟩
  intro v
  rw [Relaxation.weight,pow_mul,bracket_sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _)
    (le_add_of_nonneg_left zero_le_one) _) (hd.nonneg _)

structure Competitor (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (T : ℝ)
    (g : ℝ → Velocity → ℝ) : Prop where
  equation : Equation b γ f T g
  conserved : ∀ᵐ t ∂times T, SameMoments (g t) f
  moments : AllMoments T g
  entropy : ∀ᵐ t ∂times T,
    Integrable (fun v => g t v * log (g t v / thermal 1 0 v)) ∧
    velocityEntropy (g t) (thermal 1 0) ≤ velocityEntropy f (thermal 1 0)
  strong : RightTrace f T g
  relative : EntropyTrace f T g

theorem competitor (hl : S.Limit σ u₀) (W : Dynamics b γ) (hs : 0 ≤ s) (ht : 0 ≤ T)
    (h : Equation b γ (version S σ s) T a₄)
    (hG : ∀ᵐ t ∂times T, Gibbs (version S σ s) (a₄ t)) :
    Competitor b γ (version S σ s) T a₄ := by
  have hv := version_limit hl
  have hf := hv.density s hs
  have hi := (hv.quadratic hs energy_test).1
  have he := (hv.relative hs zero_lt_one 0).1
  obtain ⟨c,hc,A,hA,hb⟩ := version_floor S σ hs
  have hfl : LongTime.Floor (version S σ s) c A := ⟨hc,hA,hb s (right_mem_Icc.mpr hs)⟩
  refine ⟨h,h.conserves W hf hi,h.moments_of_initial W hf (slice_moments hv hs),?_,
    right_trace h W ht hf he hG,
    entropy_trace h W ht hf (version_density hl hs) hfl hi he hG⟩
  obtain ⟨J,hJ⟩ := h.admissible
  filter_upwards [hJ.almost,hG] with t ht hg
  have hh := hg.entropy ht.density
  exact ⟨hh.integrable,hh.le⟩

end Renewal
end FengWangKac.Boltzmann
