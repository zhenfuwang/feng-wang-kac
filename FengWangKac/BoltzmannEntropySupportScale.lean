import FengWangKac.BoltzmannEntropySupportDepthPair
import FengWangKac.BoltzmannEntropySupportDepthTest

/-! # Splitting the collision weight at the parabolic scale -/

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

def weight (γ r : ℝ) := r^(γ+2)

theorem weight_nn (hr : 0 < r) (γ : ℝ) : 0 ≤ weight γ r := Real.rpow_nonneg hr.le _

theorem split_price (hγ : VerySoft γ) (hr : 0 < r) (v : Velocity) :
    ‖v‖^γ * ‖v‖^2 ≤ weight γ r * (1 + r^2 * inverse v) := by
  have hw := weight_nn hr γ
  have hi := inverse_nn v
  by_cases hv : v = 0
  · rw [hv,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg hw (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (inverse_nn _)))
  have hp := norm_pos_iff.mpr hv
  rw [← Real.rpow_two,← Real.rpow_add hp]
  rcases le_total r ‖v‖ with h|h
  · exact (Real.rpow_le_rpow_of_nonpos hr h (by linarith [hγ.2] : γ+2 ≤ 0)).trans
      (le_mul_of_one_le_right hw (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hi)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hw)
  unfold inverse weight
  rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity),← Real.rpow_two,← Real.rpow_two,
    ← Real.rpow_add hp,← Real.rpow_add hr]
  exact Real.rpow_le_rpow hp.le h (by linarith [hγ.1])

theorem second_price (hh : Density h) (hγ : VerySoft γ) (hi : InverseBound h H₁)
    (hr : 0 < r) (v : Velocity) :
    Expected volume (fun w => speed (v,w)^γ * speed (v,w)^2*h w)
      (weight γ r * (1+r^2*H₁)) := by
  have h₀ : Expected volume h 1 := ⟨hh.integrable,hh.mass.le⟩
  have hm := hh.measurable
  refine ((h₀.add ((hi v).scale (sq_nonneg r))).scale (weight_nn hr γ)).mono
    (by unfold speed relative; fun_prop)
    (fun w => mul_nonneg (mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (sq_nonneg _))
      (hh.nonneg w)) (fun w => ?_)
  rw [show speed (v,w) = speed (w,v) from speed_swap (w,v)]
  exact (mul_le_mul_of_nonneg_right (split_price hγ hr (w-v)) (hh.nonneg w)).trans_eq (by ring)

end EntropySupport
end FengWangKac.Boltzmann
