import FengWangKac.BoltzmannEntropySupportCeiling

/-! # Exponential change of reference on one empirical upper tail -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace EntropySupport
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

def normalization (p : Observable) := ∫ v, expWeight reference p.ψ 1 v
def threshold (f : Velocity → ℝ) (p : Observable) :=
  initialCost f + log (normalization p)

def high (f : Velocity → ℝ) (p : Observable) (δ : ℝ) (n : ℕ) :=
  {V : Configuration n | n * (threshold f p + 2*δ) < sampleSum p.ψ V}

theorem high_meas (f : Velocity → ℝ) (p : Observable) (δ : ℝ) (n : ℕ) :
    MeasurableSet (high f p δ n) :=
  measurableSet_lt measurable_const (measurable_sampleSum p.regular.meas)

theorem tilt_int (p : Observable) : Integrable (expWeight reference p.ψ 1) := by
  have hi : Integrable (fun v => exp (1*p.ψ v) * reference v) :=
    reference_density.integrable.bdd_mul
      ((measurable_const.mul p.regular.meas).exp.aestronglyMeasurable)
      ⟨exp p.M,fun v => (Real.norm_of_nonneg (exp_pos _).le).trans_le
        (Real.exp_le_exp.mpr (by rw [one_mul]; exact (p.regular.range _).2))⟩
  exact hi.congr (ae_of_all _ fun _ => mul_comm _ _)

theorem normalization_ge (p : Observable) : 1 ≤ normalization p := by
  rw [← reference_density.mass]
  refine integral_mono reference_density.integrable (tilt_int p) (fun v => ?_)
  exact le_mul_of_one_le_right (reference_density.pos v).le
    (Real.one_le_exp_iff.mpr (by rw [one_mul]; exact (p.regular.range _).1))

theorem high_point (p : Observable) (h : V ∈ high f p δ n) :
    ceiling (initialCost f+δ) V ≤
      exp (-(n:ℝ)*δ-n*log (normalization p)) * tensorDensity (expWeight reference p.ψ 1) V := by
  rw [ceiling,← tensor_expWeight,expWeight,one_mul,mul_left_comm,mul_comm _ (tensorDensity reference V),
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (tensorDensity_pos reference_density.pos _).le
  rw [Real.exp_le_exp]
  change n*(initialCost f + log (normalization p) + 2*δ) < sampleSum p.ψ V at h
  linarith only [h]

theorem high_gaussian (f : Velocity → ℝ) (p : Observable) (δ : ℝ) (n : ℕ) :
    (∫ V in high f p δ n, ceiling (initialCost f+δ) V) ≤ exp (-(n:ℝ)*δ) := by
  have h₁ : Integrable (ceiling (n := n) (initialCost f+δ)) := by
    rw [ceiling_profile]
    exact profile_integrable _ (by norm_num)
  have h₂ := (tensorDensity_integrable (N := n) (tilt_int p)).const_mul
    (exp (-(n:ℝ)*δ-n*log (normalization p)))
  refine (integral_mono_ae h₁.integrableOn h₂.integrableOn
    ((ae_restrict_mem (high_meas f p δ n)).mono (fun _ hh => high_point p hh))).trans ?_
  refine (integral_mono_measure Measure.restrict_le_self ?_ h₂).trans_eq ?_
  · exact ae_of_all _ fun V => mul_nonneg (exp_pos _).le
      (tensorDensity_nonneg (fun v => mul_nonneg (reference_density.pos v).le (exp_pos _).le) _)
  rw [integral_const_mul,integral_tensorDensity,Real.exp_sub,Real.exp_nat_mul,
    Real.exp_log (zero_lt_one.trans_le (normalization_ge p))]
  exact div_mul_cancel₀ _ (pow_ne_zero n (zero_lt_one.trans_le (normalization_ge p)).ne')

end EntropySupport
end FengWangKac.Boltzmann
