import FengWangKac.BoltzmannRenewalFloor

/-! # Relative entropy to a rough datum with only a Gaussian floor -/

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

theorem cross_eq (hl : LongTime.Floor f d D) (hp : PositiveDensity f) (g : Velocity → ℝ)
    (v : Velocity) :
    g v*log (g v/f v) = logFloor d D g v*g v - logFloor d D f v*g v := by
  by_cases hv : g v = 0
  · simp [hv]
  have hb : 0 < bell d D v := mul_pos hl.amplitude (exp_pos _)
  rw [logFloor,logFloor,log_div hv (hp.pos v).ne',log_div hv hb.ne',
    log_div (hp.pos v).ne' hb.ne']
  ring

theorem cross_finite (hf : Density f) (hp : PositiveDensity f)
    (hl : LongTime.Floor f d D) (hg : Density g)
    (hi : Integrable (fun v => logFloor d D g v*g v)) :
    Integrable (fun v => logFloor d D f v*g v) := by
  refine (hi.add hf.integrable).mono'
    ((floor_meas hf d D).mul hg.measurable).aestronglyMeasurable ?_
  filter_upwards with v
  have hh := log_lower (hg.nonneg v) (hp.pos v)
  rw [cross_eq hl hp g v] at hh
  rw [Real.norm_of_nonneg (mul_nonneg (floor_nn hl v) (hg.nonneg v)),Pi.add_apply]
  linarith only [hh]

theorem cross_bound (hf : Density f) (hp : PositiveDensity f)
    (hl : LongTime.Floor f d D) (hg : Density g)
    (he : Expected volume (fun v => logFloor d D g v * g v) (scalar (logFloor d D f) f)) :
    Expected volume (fun v => g v*log (g v/f v))
      (scalar (logFloor d D f) f - scalar (logFloor d D f) g) := by
  have hj := cross_finite hf hp hl hg he.integrable
  simp_rw [cross_eq hl hp g]
  refine ⟨he.integrable.sub hj,?_⟩
  rw [integral_sub he.integrable hj]
  exact sub_le_sub he.le le_rfl

end Renewal
end FengWangKac.Boltzmann
