import FengWangKac.BoltzmannHSLxwProduct

/-! # Cauchy convergence of the selected densities in time-space -/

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

theorem Steps.paired (ha : Steps a₁) (hb : Steps a₃) (F : Control → Control → ℝ) :
    StronglyMeasurable (fun t => F (a₁ t) (a₃ t)) := by
  induction ha with
  | constant a => exact hb.strong (F a)
  | @prepend x s a _ ih =>
    simp only [ite_apply,apply_ite F]
    exact StronglyMeasurable.ite measurableSet_Iic (hb.strong (F x)) ih

theorem Steps.deficit (ha : Steps a₁) (hb : Steps a₃) (T : ℝ) (hε : 0 < ε) :
    Integrable (fun t => excess ε (a₁ t) (a₃ t)) (times T) := by
  refine (integrable_const (2:ℝ)).mono' (ha.paired hb (excess ε)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (show 0 ≤ excess ε (a₁ t) (a₃ t) from le_max_left _ _)]
  exact excess_le hε _ _

theorem Steps.tv_int (ha : Steps a₁) (hb : Steps a₃) (T : ℝ) :
    Integrable (fun t => velocityL1 (a₁ t).f (a₃ t).f) (times T) := by
  refine (integrable_const (2:ℝ)).mono'
    (ha.paired hb (fun x y => velocityL1 x.f y.f)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (velocityL1_nonneg _ _)]
  exact tv_pair (a₁ t).site.density (a₃ t).site.density

end Transport
end FengWangKac.Boltzmann
