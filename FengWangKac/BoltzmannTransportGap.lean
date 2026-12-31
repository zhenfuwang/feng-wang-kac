import FengWangKac.BoltzmannTransportTerminal
import FengWangKac.BoltzmannHSUbdChaos

/-! # Detection of any terminal failure of factorization by one smooth scalar observable -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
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

theorem rigid (B : Mixture b γ f I U) (p : Observable) (T u : ℝ)
    (h : terminalGap B T p u ≤ 0) :
    ∀ᵐ ξ ∂(B.mix T).μ, scalar p.ψ ((B.mix T).f ξ) = u := by
  let Y := fun ξ => min (1:ℝ) |scalar p.ψ ((B.mix T).f ξ) - u|
  have hn (ξ) : 0 ≤ Y ξ := le_min zero_le_one (abs_nonneg _)
  have hm : Measurable Y :=
    measurable_const.min ((scalar_measurable (B.mix T) p.regular.meas).sub measurable_const).abs
  have hi : Integrable Y (B.mix T).μ := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (hn ξ)]
    exact min_le_left _ _
  have he := (integral_eq_zero_iff_of_nonneg hn hi).mp
    (le_antisymm h (integral_nonneg hn))
  filter_upwards [he] with ξ hξ
  by_contra hh
  have hp : 0 < Y ξ := lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr hh))
  exact hp.ne' hξ

theorem mixture_factor (B : Mixture b γ f I U) (hl : S.Limit φ u₀)
    (ht : 0 ≤ T) (h : ∀ p : Observable, terminalGap B T p (scalar p.ψ (u₀ T)) ≤ 0) :
    ∀ k, U k T =ᵐ[volume] tensorDensity (u₀ T) := by
  let P := ensemble (reading 0 0)
  have hf := hl.density T ht
  have he : ∀ᵐ ξ ∂(B.mix T).μ, (B.mix T).f ξ =ᵐ[volume] u₀ T := by
    filter_upwards [ae_all_iff.mpr (fun i => rigid B (P i) T _ (h (P i)))] with ξ hξ
    exact (ensemble_complete _).separate ((B.mix T).density ξ) hf hξ
  apply B.factor hl ht
  refine (integral_eq_zero_iff_of_nonneg
    (fun ξ => (positiveMass_range hf ((B.mix T).density ξ)).1) (total_int (B.mix T) hf)).mpr ?_
  filter_upwards [he] with ξ hξ
  have hv := (distance_positiveMass hf ((B.mix T).density ξ)).symm.trans
    (distance_zero_of_ae hξ.symm)
  exact (mul_eq_zero.mp hv).resolve_left two_ne_zero

/-- A genuine failure at the level of the hierarchy produces a
deterministic trajectory separated from the reference on a set of
positive time measure. -/
theorem witness (B : Mixture b γ f I U) (hf : Density f) (hl : S.Limit φ u₀)
    (ht : 0 < T) (hm : Budget U T M)
    (hd : ¬ U k T =ᵐ[volume] tensorDensity (u₀ T)) :
    ∃ g, Equation b γ f T g ∧ ¬ (∀ᵐ t ∂times T, g t =ᵐ[volume] u₀ t) := by
  have h : ¬ ∀ p : Observable, terminalGap B T p (scalar p.ψ (u₀ T)) ≤ 0 :=
    fun hh => hd (mixture_factor B hl ht.le hh k)
  push_neg at h
  obtain ⟨p,hp⟩ := h
  obtain ⟨g,hg,hs⟩ := separated B hf ht.le hm p hp
  exact ⟨g,hg,fun he => hs (identified hg (dynamics B) hl p ht he)⟩

end Transport
end FengWangKac.Boltzmann
