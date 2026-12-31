import FengWangKac.BoltzmannTransportEquation

/-! # Identification at terminal time from almost everywhere agreement -/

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

theorem continuous_primitive (h : Equation b γ f T g₁) (W : Dynamics b γ)
    (p : Observable) (ht : 0 ≤ T) :
    ContinuousOn (primitive b γ f g₁ p.ψ) (Icc 0 T) := by
  obtain ⟨J,hJ⟩ := h.admissible
  have hi := hJ.drift_interval W p.regular.toProbe (right_mem_Icc.mpr ht)
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le ht] at hc
  exact continuousOn_const.add hc

theorem scalar_continuous (h : S.Limit φ u₀) (p : Observable) :
    ContinuousOn (fun s => scalar p.ψ (u₀ s)) (Ici (0:ℝ)) := by
  have hp : 0 ≤ p.M*S.modulus := mul_nonneg p.nonneg S.modulus_pos.le
  have hl : LipschitzOnWith ⟨_,hp⟩ (fun s => scalar p.ψ (u₀ s)) (Ici (0:ℝ)) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [dist_eq_norm,Real.dist_eq]
    exact (p.compare (h.density s hs) (h.density t ht)).trans
      ((mul_le_mul_of_nonneg_left (h.lipschitz hs ht) p.nonneg).trans_eq (mul_assoc _ _ _).symm)
  exact hl.continuousOn

theorem identified (h : Equation b γ f T g₁) (W : Dynamics b γ) (hl : S.Limit φ u₀)
    (p : Observable) (ht : 0 < T) (he : ∀ᵐ t ∂times T, g₁ t =ᵐ[volume] u₀ t) :
    primitive b γ f g₁ p.ψ T = scalar p.ψ (u₀ T) := by
  have hh : primitive b γ f g₁ p.ψ =ᵐ[times T] (fun s => scalar p.ψ (u₀ s)) := by
    filter_upwards [h.weak,he] with t hw he'
    refine (hw p).symm.trans (integral_congr_ae ?_)
    filter_upwards [he'] with v hv
    rw [hv]
  exact Measure.eqOn_Ioc_of_ae_eq volume hh ((continuous_primitive h W p ht.le).mono Ioc_subset_Icc_self)
    ((scalar_continuous hl p).mono (fun _ hs => hs.1.le)) (right_mem_Ioc.mpr ht)

end Transport
end FengWangKac.Boltzmann
