import FengWangKac.BoltzmannEntropySupportVariance

/-! # Variance of the initial log likelihood relative to a normalized Maxwellian -/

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

def reference := thermal 1 0
theorem reference_density : PositiveDensity reference := thermal_density zero_lt_one 0

def initialCost (f : Velocity → ℝ) := ∫ v, f v*log (f v/reference v)
def centeredLog (f : Velocity → ℝ) (v : Velocity) :=
  log (f v) - log (reference v) - initialCost f

def spread (f : Velocity → ℝ) := ∫ v, centeredLog f v ^ 2 * f v

theorem centered (hf : LogSlice f c C a A L) :
    Integrable (fun v => centeredLog f v * f v) ∧
    (∫ v, centeredLog f v * f v) = 0 := by
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary zero_lt_one 0
  have hi : Integrable (fun v => f v * log (f v/reference v)) :=
    LongTime.entropy_int hf.density hf.bounds hg.density hg.bounds
  have he : (fun v => centeredLog f v * f v) =
      fun v => f v * log (f v/reference v) - initialCost f * f v := by
    funext v
    rw [centeredLog,log_div (hf.density.pos v).ne' (reference_density.pos v).ne']
    ring
  rw [he]
  refine ⟨hi.sub (hf.density.integrable.const_mul _),?_⟩
  rw [integral_sub hi (hf.density.integrable.const_mul _),integral_const_mul,
    hf.density.mass,mul_one]
  exact sub_self _

theorem centered_square (hf : LogSlice f c C a A L) :
    Integrable (fun v => centeredLog f v ^ 2 * f v) := by
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary zero_lt_one 0
  have hi := LongTime.log_int hf.density hf.bounds hf.density hf.bounds
    (show 0 < 2 by decide)
  have hj := LongTime.log_int hf.density hf.bounds hg.density hg.bounds
    (show 0 < 2 by decide)
  have hm := hf.continuous.measurable
  have hn : Measurable reference := hg.measurable
  refine (((hi.add hj).add (hf.density.integrable.const_mul (initialCost f ^ 2))).const_mul 3).mono'
    (by unfold centeredLog; fun_prop) ?_
  filter_upwards with v
  change ‖centeredLog f v ^ 2 * f v‖ ≤
    3*(log (f v)^2*f v+log (reference v)^2*f v+initialCost f^2*f v)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.density.pos _).le),
    ← add_mul,← add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf.density.pos _).le
  unfold centeredLog
  nlinarith only [sq_nonneg (log (f v)+log (reference v)),sq_nonneg (log (f v)+initialCost f),
    sq_nonneg (log (reference v)-initialCost f)]

theorem likelihood (hf : PositiveDensity f) (V : Configuration n) :
    log (tensorDensity f V) - log (tensorDensity reference V) =
      sampleSum (centeredLog f) V + n*initialCost f := by
  simp only [log_tensor hf,log_tensor reference_density,sampleSum,centeredLog,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end EntropySupport
end FengWangKac.Boltzmann
