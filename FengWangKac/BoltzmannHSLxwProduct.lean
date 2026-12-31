import FengWangKac.BoltzmannHSLxwDefect

/-! # Joint measurability and the time-space L1 distance of step controls -/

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

abbrev cylinder (T : ℝ) := (times T).prod (volume : Measure Velocity)

def phase (a : ℝ → Control) (z : ℝ × Velocity) := (a z.1).f z.2

theorem Steps.joint (ha : Steps a₁) : Measurable (phase a₁) := by
  classical
  induction ha with
  | constant a => exact a.site.density.measurable.comp measurable_snd
  | @prepend x s a _ ih =>
    have hm : MeasurableSet {z : ℝ × Velocity | z.1 ≤ s} :=
      measurableSet_le measurable_fst measurable_const
    convert Measurable.ite hm (x.site.density.measurable.comp measurable_snd) ih using 1
    · ext z
      by_cases hz : z.1 ≤ s <;> simp [phase,hz]
    · exact fun z => inferInstanceAs (Decidable (z.1 ≤ s))

theorem Steps.phase_int (ha : Steps a₁) (T : ℝ) : Integrable (phase a₁) (cylinder T) := by
  refine (integrable_prod_iff ha.joint.aestronglyMeasurable).mpr
    ⟨.of_forall (fun t => (a₁ t).site.density.integrable),?_⟩
  refine (integrable_const (1:ℝ)).congr (.of_forall fun t => ?_)
  simp only [phase,Real.norm_of_nonneg ((a₁ t).site.density.nonneg _)]
  exact (a₁ t).site.density.mass.symm

def Steps.state (ha : Steps a₁) (T : ℝ) : Lp ℝ 1 (cylinder T) :=
  (ha.phase_int T).toL1 _

theorem Steps.recover (ha : Steps a₁) (T : ℝ) :
    (ha.state T : ℝ × Velocity → ℝ) =ᵐ[cylinder T] phase a₁ := (ha.phase_int T).coeFn_toL1

theorem Steps.distance (ha : Steps a₁) (hb : Steps a₃) (T : ℝ) :
    dist (ha.state T) (hb.state T) =
      ∫ t, velocityL1 (a₁ t).f (a₃ t).f ∂times T := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  have hh : Integrable (fun z => ‖phase a₁ z - phase a₃ z‖) ((times T).prod volume) :=
    ((ha.phase_int T).sub (hb.phase_int T)).norm
  calc
    _ = ∫ z, ‖phase a₁ z - phase a₃ z‖ ∂cylinder T := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ha.state T) (hb.state T),ha.recover T,hb.recover T]
        with z hz hz₁ hz₂
      rw [hz,Pi.sub_apply,hz₁,hz₂]
    _ = _ := by
      rw [integral_prod _ hh]
      simp only [velocityL1,phase,Real.norm_eq_abs]

end Transport
end FengWangKac.Boltzmann
