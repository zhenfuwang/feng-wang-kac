import FengWangKac.BoltzmannEntropySupportChaos

/-! # A change of product reference in the exponential ceiling estimate -/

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

theorem log_lower (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x*log (x/y)+y := by
  rcases hx.eq_or_lt with h|h
  · simpa [← h] using hy.le
  have hh := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hy h)) h.le
  rw [log_div hy.ne' h.ne',sub_mul (y/x),div_mul_cancel₀ _ h.ne'] at hh
  rw [log_div h.ne' hy.ne']
  linarith

theorem excess_change (hx : 0 ≤ x) (hy : 0 < y) (hq : 0 < q) (z : ℝ) :
    max (x-z) 0 ≤ q⁻¹ * (x*log (x/y)+y) + max (exp q * y - z) 0 := by
  have hh : max (x-exp q*y) 0 ≤ q⁻¹ * (x*log (x/y)+y) := by
    have hp := mul_nonneg (inv_pos.mpr hq).le (log_lower hx hy)
    refine max_le ?_ hp
    rcases le_total x (exp q*y) with h|h
    · exact (sub_nonpos.mpr h).trans hp
    have hu : q ≤ log (x/y) := Real.le_log_iff_exp_le (div_pos
      ((mul_pos (exp_pos q) hy).trans_le h) hy) |>.mpr ((le_div_iff₀ hy).mpr h)
    refine (sub_le_self _ (mul_pos (exp_pos q) hy).le).trans ?_
    rw [le_inv_mul_iff₀ hq,mul_comm]
    exact (mul_le_mul_of_nonneg_left hu hx).trans (le_add_of_nonneg_right hy.le)
  exact max_le (by linarith only [(le_max_left _ _).trans hh,le_max_left (exp q*y-z) 0])
    (add_nonneg ((le_max_right _ _).trans hh) (le_max_right _ _))

theorem renyi_change (hy : 0 < y) (hz : 0 < z) (hr : 0 < r) (K q : ℝ) :
    max (exp q*y-exp K*z) 0 ≤ exp (q-r*(K-q)) * (y*exp (r*log (y/z))) := by
  have hp : 0 < exp (q-r*(K-q)) * (y*exp (r*log (y/z))) := by positivity
  refine max_le ?_ hp.le
  rcases le_total (exp q*y) (exp K*z) with h|h
  · exact (sub_nonpos.mpr h).trans hp.le
  have hl : K-q ≤ log (y/z) := by
    rw [Real.le_log_iff_exp_le (div_pos hy hz),exp_sub,div_le_div_iff₀ (exp_pos _) hz]
    exact h.trans_eq (mul_comm _ _)
  refine (sub_le_self _ (mul_pos (exp_pos K) hz).le).trans ?_
  rw [← mul_assoc,mul_right_comm (exp _),← exp_add]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hy.le
  linarith only [mul_le_mul_of_nonneg_left hl hr.le]

end Renewal
end FengWangKac.Boltzmann
