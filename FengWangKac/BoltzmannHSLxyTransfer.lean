import FengWangKac.BoltzmannHSLxyExcess

/-! # Passage to the physical collision drift without a velocity cutoff -/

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

structure Realization (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (P : ℕ → Observable) (T u K L : ℝ) (a : ℕ → ℝ → Control)
    (g : ℝ → Velocity → ℝ) (J : ℝ → ℝ) : Prop where
  paths : Selection b γ f P T u K L a
  limit : Admissible T g J
  strong : ∀ᵐ t ∂times T, Tendsto (fun n => velocityL1 (a n t).f (g t)) atTop (𝓝 0)

variable (H₀ : Realization b γ f P₁ T u K L a₂ a₄ J₀) (W : Dynamics b γ)

include H₀ in
theorem Realization.residual_meas (b : Angular) (γ ε : ℝ) (p : Observable) (n : ℕ) :
    Measurable (fun t => residual b γ ε p (a₂ n t) (a₄ t) (J₀ t)) := by
  have hh := H₀.paths.steps n
  have hm := (hh.strong (fun a => flow (full b γ) a.f p.ψ)).measurable
  exact measurable_const.max (((hm.sub (H₀.limit.meas_drift _ p.regular.meas)).norm).sub
    (measurable_const.mul ((((hh.strong Control.cost).measurable).add measurable_const).add
      H₀.limit.measurable)))

include H₀ W in
theorem Realization.residual_vanish (hε : 0 < ε) (p : Observable) :
    Tendsto (fun n => ∫ t, residual b γ ε p (a₂ n t) (a₄ t) (J₀ t) ∂times T)
      atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := residual_bound W hε p
  rw [← integral_zero (μ := times T) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (H₀.residual_meas _ _ _ p n).aestronglyMeasurable) (integrable_const _)
    (fun n => ?_) ?_
  · filter_upwards [H₀.limit.almost] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ residual b γ ε p (a₂ n t) (a₄ t) (J₀ t) from le_max_left _ _)]
    exact hM _ _ _ ht
  filter_upwards [H₀.limit.almost,H₀.strong] with t ht hv
  exact residual_zero W hε p ht hv

end Transport
end FengWangKac.Boltzmann
