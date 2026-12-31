import FengWangKac.BoltzmannRenewalExceptional

/-! # Smooth decay controls the translated gradient integral at every partner -/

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

open Decay HigherOrder HigherOrder.Spacetime
open Continuation.Partial
open scoped ContDiff

theorem derivative_decay (h : Shape 8 2 M f) (v : Velocity) :
    ‖fderiv ℝ f v‖ ≤ M * tail 8 v := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm
    (mul_nonneg h.nonneg (tail_pos 8 v).le) ?_
  intro ξ hξ
  rw [Real.norm_eq_abs]
  exact (h.component (d := 0) hξ.le).size v

theorem translated_gradient (h : Shape 8 2 M f) (hγ : VerySoft γ) :
    GradientCost γ f (M * momentCost γ 1 polynomialMass) := by
  intro w
  have hi : Expected volume (tail 8) polynomialMass := ⟨tail_int (by decide),le_rfl⟩
  have hp := hγ.translated w (tail_continuous 8).measurable
    (fun v => (tail_pos 8 v).le) (tail_one 8) hi
  rw [powerLaw_expected] at hp
  refine (hp.scale h.nonneg).mono ((measurable_id.norm.pow_const _).mul
    ((h.c1.continuous_fderiv le_rfl).norm.measurable.comp
      (measurable_const.sub measurable_id))) (fun _ => by positivity) ?_
  intro z
  have hm := h.nonneg
  have ht := tail_pos 8 (w-z)
  by_cases hz : ‖z‖ = 0
  · rw [hz,Real.zero_rpow (by linarith [hγ.2] : γ+1 ≠ 0),zero_mul]
    positivity
  rw [Real.rpow_add_one hz]
  calc
    _ ≤ ‖z‖^γ * (1+‖z‖^2) * (M * tail 8 (w-z)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖z‖-1)])
        (by positivity)) (derivative_decay h _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Renewal
end FengWangKac.Boltzmann
