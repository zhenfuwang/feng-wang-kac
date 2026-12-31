import FengWangKac.BoltzmannHSLxyPrimitive

/-! # Passing a countable family of observations through the collision operator -/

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

theorem Slice.flow_limit (h : Slice f M) (W : Dynamics b γ)
    (hb : ∀ i, (P₁ (σ i)).K = R ∧ (P₁ (σ i)).M = R)
    (ht : ∀ v, Tendsto (fun i => (P₁ (σ i)).ψ v) atTop (𝓝 (p₁.ψ v))) :
    Tendsto (fun i => flow (full b γ) f (P₁ (σ i)).ψ) atTop
      (𝓝 (flow (full b γ) f p₁.ψ)) := by
  have hi := (displacement_bound h.density W.soft
    (inverse_rough h.density h.fisher) (sq_nonneg _) W.moment).integrable
  refine tendsto_integral_of_dominated_convergence (fun e => R*displacement f e)
    (fun i => (motion_meas h.density.measurable (P₁ (σ i)).regular.meas).aestronglyMeasurable)
    (hi.const_mul _) (fun i => ?_) ?_
  · filter_upwards with e
    rw [← (hb i).1]
    exact (P₁ (σ i)).regular.dominated h.density e
  filter_upwards with e
  exact ((ht _).sub (ht _)).mul_const _

theorem Admissible.drift_limit (h : Admissible T a₄ J₀) (W : Dynamics b γ)
    (hb : ∀ i, (P₁ (σ i)).K = R ∧ (P₁ (σ i)).M = R)
    (hs : ∀ v, Tendsto (fun i => (P₁ (σ i)).ψ v) atTop (𝓝 (p₁.ψ v)))
    (ht : t ∈ Icc 0 T) :
    Tendsto (fun i => ∫ r in (0:ℝ)..t, flow (full b γ) (a₄ r) (P₁ (σ i)).ψ)
      atTop (𝓝 (∫ r in (0:ℝ)..t, flow (full b γ) (a₄ r) p₁.ψ)) := by
  have hi : Integrable (fun s => R*((1+J₀ s)*ClassicalUpgrade.moment b)) (times T) :=
    (((integrable_const _).add h.total).mul_const _).const_mul _
  have hm : volume.restrict (Ioc (0:ℝ) t) ≤ times T :=
    Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  simp only [intervalIntegral.integral_of_le ht.1]
  refine tendsto_integral_of_dominated_convergence _
    (fun i => (h.meas_drift _ (P₁ (σ i)).regular.meas).aestronglyMeasurable)
    (hi.mono_measure hm) (fun i => ?_) ?_
  · filter_upwards [ae_mono hm h.almost] with s hh
    have hx := (P₁ (σ i)).regular.bound_flow hh.density W.soft
      (inverse_rough hh.density hh.fisher) (sq_nonneg _) W.moment
    rwa [sq_sqrt hh.nonneg,(hb i).1] at hx
  filter_upwards [ae_mono hm h.almost] with s hh
  exact hh.flow_limit W hb hs

theorem Admissible.primitive_limit (h : Admissible T a₄ J₀) (W : Dynamics b γ)
    (hf : Density f)
    (hb : ∀ i, (P₁ (σ i)).K = R ∧ (P₁ (σ i)).M = R)
    (hs : ∀ v, Tendsto (fun i => (P₁ (σ i)).ψ v) atTop (𝓝 (p₁.ψ v)))
    (ht : t ∈ Icc 0 T) :
    Tendsto (fun i => primitive b γ f a₄ (P₁ (σ i)).ψ t)
      atTop (𝓝 (primitive b γ f a₄ p₁.ψ t)) :=
  (scalar_limit hf p₁ hb hs).add (h.drift_limit W hb hs ht)

end Transport
end FengWangKac.Boltzmann
