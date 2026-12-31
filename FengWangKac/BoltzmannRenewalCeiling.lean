import FengWangKac.BoltzmannRenewalTilt
import FengWangKac.BoltzmannRenewalExcess

/-! # Excess above the new Gaussian threshold in terms of the current specific entropy -/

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

theorem Tilt.scaled (h : Tilt g δ r q) (n : ℕ) :
    exp (n*q-r*(n*(initialCost g+δ)-n*q)) *
      renyiMoment r g EntropySupport.reference ^ n ≤ exp (-(n:ℝ)*q) := by
  rw [← Real.exp_log h.moment,← Real.exp_nat_mul,← Real.exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h.budget (Nat.cast_nonneg (α := ℝ) n)]

theorem ceiling_int (K : ℝ) (n : ℕ) : Integrable (ceiling (n := n) K) :=
  (tensorDensity_integrable reference_density.integrable).const_mul _

theorem Tilt.integrated (h : Tilt g δ r q) (hg : PositiveDensity g)
    (hn : 0 < (n:ℝ)) (he : EntropyPair F₂ (tensorDensity g)) :
    (∫ V, max (F₂ V - ceiling (initialCost g + δ) V) 0) ≤
      (normalizedEntropy F₂ (tensorDensity g) + (n:ℝ)⁻¹)/q + exp (-(n:ℝ)*q) := by
  let A := (n:ℝ)*q
  let K := (n:ℝ)*(initialCost g+δ)
  let c := exp (A-r*(K-A))
  have hi : Integrable (fun V => max (F₂ V - ceiling (initialCost g + δ) V) 0) :=
    (he.integrable_left.sub (ceiling_int _ n)).pos_part
  have hj : Integrable (fun V => entropyDensity F₂ (tensorDensity g) V + tensorDensity g V) :=
    he.integrable.add he.integrable_right
  have hk := tensorDensity_integrable (N := n) h.finite
  refine (integral_mono_ae hi ((hj.const_mul A⁻¹).add (hk.const_mul c)) ?_).trans ?_
  · filter_upwards [he.nonneg] with V hv
    simp only [Pi.add_apply]
    refine (excess_change hv (tensorDensity_pos hg.pos V) (mul_pos hn h.rate)
      (ceiling (initialCost g + δ) V)).trans (add_le_add le_rfl ?_)
    rw [tensorDensity_renyiIntegrand hg reference_density]
    exact renyi_change (tensorDensity_pos hg.pos V) (tensorDensity_pos reference_density.pos V)
      h.positive K A
  rw [integral_add' (hj.const_mul _) (hk.const_mul _),integral_const_mul,
    integral_add he.integrable he.integrable_right,he.reference_mass,integral_const_mul,
    integral_tensorDensity]
  refine add_le_add ?_ (h.scaled n)
  unfold A normalizedEntropy
  rw [mul_inv]
  exact le_of_eq (by ring)

end Renewal
end FengWangKac.Boltzmann
