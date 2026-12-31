import FengWangKac.BoltzmannRenewalTrace

/-! # Factorization extends to the right endpoint of a half-open time interval -/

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

variable {U₁ : ∀ k, ℝ → Configuration k → ℝ}

theorem endpoint (hu : Hierarchy b γ f I U) (hv : Hierarchy b γ f I U₁)
    (hb : First b) (hγ : VerySoft γ) (ht : 0 < t)
    (he : ∀ s ∈ Ico (0:ℝ) t, U k s =ᵐ[volume] U₁ k s) :
    U k t =ᵐ[volume] U₁ k t := by
  have hh (m : ℕ) (W : Configuration k) : particleMollify m (U k t) W =
      particleMollify m (U₁ k t) W := by
    obtain ⟨L,hl⟩ := kernel_cost k m
    let A := k * Marginal.price b L I
    have hp : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (Marginal.price_nonneg _ hl.nonneg _)
    rw [← sub_eq_zero,← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
    let δ := ε/(2*A+1)
    have hd : 0 < δ := by unfold δ; positivity
    let s := t-min δ t
    have hs : s ∈ Ico (0:ℝ) t :=
      ⟨sub_nonneg.mpr (min_le_right _ _),sub_lt_self _ (lt_min hd ht)⟩
    have heq : particleMollify m (U k s) W = particleMollify m (U₁ k s) W := by
      refine integral_congr_ae ?_
      filter_upwards [he s hs] with V hV
      rw [hV]
    have h₁ := hu.smooth_time hb hγ hs.1 hs.2.le hl W
    have h₂ := hv.smooth_time hb hγ hs.1 hs.2.le hl W
    rw [← heq,norm_sub_rev] at h₂
    refine (norm_sub_le_norm_sub_add_norm_sub _ (particleMollify m (U k s) W) _).trans ?_
    have h₃ := mul_le_mul_of_nonneg_left (show t-s ≤ δ by
      unfold s; rw [sub_sub_cancel]; exact min_le_left _ _) hp
    have h₄ : δ*(2*A+1) = ε := div_mul_cancel₀ _ (by positivity)
    unfold A at *
    linarith only [h₁,h₂,h₃,h₄,hd]
  filter_upwards [particleMollify_ae_tendsto (hu.law k t ht.le).integrable.locallyIntegrable,
    particleMollify_ae_tendsto (hv.law k t ht.le).integrable.locallyIntegrable] with W ha hc
  exact tendsto_nhds_unique (ha.congr' (Eventually.of_forall fun m => hh m W)) hc

end Renewal
end FengWangKac.Boltzmann
