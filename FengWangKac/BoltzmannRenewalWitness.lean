import FengWangKac.BoltzmannRenewalShift

/-! # A competing entropy-controlled trajectory starting at a positive time -/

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

theorem fixed_factor (B : Mixture b γ f I U) (hf : Density g)
    (ht : 0 ≤ T) (h : ∀ p : Observable, terminalGap B T p (scalar p.ψ (g)) ≤ 0) :
    ∀ k, U k T =ᵐ[volume] tensorDensity (g) := by
  let P := ensemble (reading 0 0)
  have he : ∀ᵐ ξ ∂(B.mix T).μ, (B.mix T).f ξ =ᵐ[volume] g := by
    filter_upwards [ae_all_iff.mpr (fun i => rigid B (P i) T _ (h (P i)))] with ξ hξ
    exact (ensemble_complete _).separate ((B.mix T).density ξ) hf hξ
  suffices hh : Comparison.total (B.mix T) g = 0 by
    intro k
    have he' := tensor_of_total_zero (B.mix T) hf hh k
    rwa [max_eq_right ht] at he'
  refine (integral_eq_zero_iff_of_nonneg
    (fun ξ => (positiveMass_range hf ((B.mix T).density ξ)).1) (total_int (B.mix T) hf)).mpr ?_
  filter_upwards [he] with ξ hξ
  have hv := (distance_positiveMass hf ((B.mix T).density ξ)).symm.trans
    (distance_zero_of_ae hξ.symm)
  exact (mul_eq_zero.mp hv).resolve_left two_ne_zero

theorem after_identified (h : Equation b γ g T g₁) (W : Dynamics b γ) (hl : S.Limit φ u₀)
    (hs : 0 ≤ s) (p : Observable) (ht : 0 < T) (he : ∀ᵐ t ∂times T, g₁ t =ᵐ[volume] u₀ (s+t)) :
    Transport.primitive b γ g g₁ p.ψ T = scalar p.ψ (u₀ (s+T)) := by
  have hh : Transport.primitive b γ g g₁ p.ψ =ᵐ[times T] (fun t => scalar p.ψ (u₀ (s+t))) := by
    filter_upwards [h.weak,he] with t hw he'
    refine (hw p).symm.trans (integral_congr_ae ?_)
    filter_upwards [he'] with v hv
    rw [hv]
  exact Measure.eqOn_Ioc_of_ae_eq volume hh ((continuous_primitive h W p ht.le).mono Ioc_subset_Icc_self)
    ((scalar_continuous hl p).comp (continuous_const.add continuous_id).continuousOn
      (fun _ ht => add_nonneg hs ht.1.le)) (right_mem_Ioc.mpr ht)

theorem later_witness (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hu : Marginal.Limit (particles hf.slice hb.folded hγ) φ U)
    (hs : 0 ≤ s) (ht : 0 < T) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s)
    (he : ¬ U k (s+T) =ᵐ[volume] tensorDensity (u₀ (s+T))) :
    ∃ g, Equation b γ (version S σ s) T g ∧
      (∀ᵐ t ∂times T, Gibbs (version S σ s) (g t)) ∧
      ¬ (∀ᵐ t ∂times T, g t =ᵐ[volume] u₀ (s+t)) := by
  obtain ⟨I,M,hM,B,hB⟩ := restarted hl hf hb hν hγ hg hd hu hs hp T
  have h : ¬ ∀ p : Observable, terminalGap B T p (scalar p.ψ (u₀ (s+T))) ≤ 0 :=
    fun hh => he (fixed_factor B (hl.density _ (add_nonneg hs ht.le)) ht.le hh k)
  push_neg at h
  obtain ⟨p,hp⟩ := h
  obtain ⟨g,hg',hG,h'⟩ := legal_separated B hB ((version_limit hl).density s hs)
    ht.le hM p hp
  exact ⟨g,hg',hG,fun hh => h' (after_identified hg' (dynamics B) hl hs p ht hh)⟩

end Renewal
end FengWangKac.Boltzmann
