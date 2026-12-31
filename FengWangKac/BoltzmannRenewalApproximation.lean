import FengWangKac.BoltzmannRenewalWitness

/-! # Approximating an arbitrary finite-entropy density by a smooth Gaussian tilt -/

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

def tiltDensity (p : Observable) (v : Velocity) :=
  expWeight EntropySupport.reference p.ψ 1 v / EntropySupport.normalization p

theorem tilt_positive (p : Observable) : PositiveDensity (tiltDensity p) := by
  have hp := zero_lt_one.trans_le (normalization_ge p)
  refine ⟨fun v => div_pos (mul_pos (reference_density.pos v) (exp_pos _)) hp,?_⟩
  unfold tiltDensity
  rw [integral_div]
  exact div_self hp.ne'

theorem tilt_log (p : Observable) (g : Velocity → ℝ) (v : Velocity) :
    g v * log (g v/tiltDensity p v) = g v * log (g v/EntropySupport.reference v) -
      p.ψ v*g v + log (EntropySupport.normalization p)*g v := by
  by_cases hv : g v = 0
  · simp [hv]
  rw [log_div hv ((tilt_positive p).pos v).ne', log_div hv (reference_density.pos v).ne',
    tiltDensity,expWeight,one_mul,log_div (mul_pos (reference_density.pos v) (exp_pos _)).ne'
      (zero_lt_one.trans_le (normalization_ge p)).ne',
    log_mul (reference_density.pos v).ne' (exp_pos _).ne',log_exp]
  ring

theorem tilt_distance (hg : Density g)
    (hi : Integrable (fun v => g v*log (g v/EntropySupport.reference v)))
    (p : Observable) :
    velocityL1 g (tiltDensity p) ≤
      √(2*(EntropySupport.initialCost g + log (EntropySupport.normalization p) - scalar p.ψ g)) := by
  have hj := p.int hg
  have hk := hg.integrable.const_mul (log (EntropySupport.normalization p))
  have hm : Integrable (fun v =>
      g v * log (g v/EntropySupport.reference v) - p.ψ v*g v) := hi.sub hj
  have he : Integrable (fun v => g v*log (g v/tiltDensity p v)) := by
    simp_rw [tilt_log]
    exact hm.add hk
  refine (density_pinsker hg (tilt_positive p) he).trans_eq ?_
  unfold velocityEntropy
  simp_rw [tilt_log]
  rw [integral_add hm hk,integral_sub hi hj,integral_const_mul,hg.mass,mul_one]
  unfold EntropySupport.initialCost scalar
  congr 2
  ring

end Renewal
end FengWangKac.Boltzmann
