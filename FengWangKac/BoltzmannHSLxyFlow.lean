import FengWangKac.BoltzmannHSLxxFatou

/-! # Time integrability of the limiting collision drift -/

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

theorem Admissible.meas_drift (h : Admissible T a₄ J₀) (U : Rate) (hm : Measurable ψ) :
    Measurable (fun t => flow U (a₄ t) ψ) := by
  letI : SFinite events := Measure.prod.instSFinite (μ := (volume : Measure Pair)) (ν := surface)
  have hp : Measurable (fun z : ℝ × Event => product (a₄ z.1) (a₄ z.1) (before z.2)) :=
    (h.joint.comp (measurable_fst.prodMk (before_meas.fst.comp measurable_snd))).mul
      (h.joint.comp (measurable_fst.prodMk (before_meas.snd.comp measurable_snd)))
  simp only [flow_raw]
  exact (((U.measurable.comp measurable_snd).mul
    (((impact_meas hm).comp measurable_snd).mul hp)).stronglyMeasurable.integral_prod_right'
      (ν := events)).measurable

theorem Admissible.drift_int (h : Admissible T a₄ J₀) (W : Dynamics b γ)
    (hp : Probe ψ K) :
    Integrable (fun t => flow (full b γ) (a₄ t) ψ) (times T) := by
  have hi : Integrable (fun t => K*((1+J₀ t)*ClassicalUpgrade.moment b)) (times T) :=
    (((integrable_const _).add h.total).mul_const _).const_mul _
  refine hi.mono' (h.meas_drift _ hp.meas).aestronglyMeasurable ?_
  filter_upwards [h.almost] with t ht
  have hh := hp.bound_flow ht.density W.soft (inverse_rough ht.density ht.fisher)
    (sq_nonneg _) W.moment
  rwa [sq_sqrt ht.nonneg] at hh

theorem Admissible.drift_interval (h : Admissible T a₄ J₀) (W : Dynamics b γ)
    (hp : Probe ψ K) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun t => flow (full b γ) (a₄ t) ψ) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    ((h.drift_int W hp).mono_measure (Measure.restrict_mono
      (Ioc_subset_Ioc_right ht.2) le_rfl))

end Transport
end FengWangKac.Boltzmann
