import FengWangKac.BoltzmannHSLxwCauchy

/-! # Jointly measurable time-space limits of deterministic selections -/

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

theorem Selection.comp (h : Selection b γ f P₁ T u K L a₂) (hφ : StrictMono φ) :
    Selection b γ f P₁ T u K L (a₂ ∘ φ) where
  steps n := h.steps _
  budget n := h.budget _
  small i n hn := (h.small i _ (hn.trans (hφ.id_le n))).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hφ.id_le n))
  separated n := h.separated _

theorem Selection.joint_subsequence (h : Selection b γ f P₁ T u K L a₂)
    (W : Dynamics b γ) (hT : 0 ≤ T) (hL : 0 < L) (hP : CompleteList P₁) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ F : ℝ × Velocity → ℝ,
      Measurable F ∧ Integrable F (cylinder T) ∧ (∀ z, 0 ≤ F z) ∧
      Tendsto (fun n => ∫ z, ‖phase ((a₂ ∘ σ) n) z - F z‖ ∂cylinder T) atTop (𝓝 0) := by
  obtain ⟨φ,hφ,hc⟩ := h.readings W hT hL
  have hs := h.comp hφ
  obtain ⟨Y,hY⟩ := cauchySeq_tendsto_of_complete (hs.cauchy hT hL hP hc)
  have hi := L1.integrable_coeFn Y
  obtain ⟨σ,hσ,hp⟩ := (tendstoInMeasure_of_tendsto_Lp hY).exists_seq_tendsto_ae
  let F (z : ℝ × Velocity) := max 0 (Y z)
  have he : F =ᵐ[cylinder T] Y := by
    filter_upwards [hp,ae_all_iff.mpr (fun n => (hs.steps n).recover T)] with z hz hh
    refine max_eq_right (ge_of_tendsto' hz (fun n => ?_))
    simp only [Function.comp_apply]
    rw [hh]
    exact ((a₂ ∘ φ) (σ n) z.1).site.density.nonneg _
  refine ⟨φ,hφ,F,measurable_const.max (Lp.stronglyMeasurable Y).measurable,
    hi.congr he.symm,(fun _ => le_max_left _ _),?_⟩
  refine (tendsto_iff_dist_tendsto_zero.mp hY).congr fun n => ?_
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ((hs.steps n).state T) Y,(hs.steps n).recover T,he]
    with z hz h₁ h₂
  rw [hz,Pi.sub_apply,h₁,h₂]

theorem Selection.joint_limit (h : Selection b γ f P₁ T u K L a₂)
    (W : Dynamics b γ) (hT : 0 ≤ T) (hL : 0 < L) (hP : CompleteList P₁) :
    ∃ a, Selection b γ f P₁ T u K L a ∧ ∃ F : ℝ × Velocity → ℝ,
      Measurable F ∧ Integrable F (cylinder T) ∧ (∀ z, 0 ≤ F z) ∧
      Tendsto (fun n => ∫ z, ‖phase (a n) z - F z‖ ∂cylinder T) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,hh⟩ := h.joint_subsequence W hT hL hP
  exact ⟨_,h.comp hσ,hh⟩

end Transport
end FengWangKac.Boltzmann
