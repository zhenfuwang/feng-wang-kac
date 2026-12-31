import FengWangKac.BoltzmannHSLxpProduct

/-! # Single paths selected from a projected continuity equation -/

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

variable {k : ℕ} {A : Coordinates H (Fin k → ℝ)}
open Continuation.Viscosity Continuation.Viscosity.Comparison
variable {F G : (Fin k → ℝ) → ℝ} {X : Cloud A Ω T C}
variable {y₀ z₀ c : Fin k → ℝ} {ψ : ℝ → ℝ}


/-- The observable defect is bounded so that the cost required to find
one trajectory is independent of the number of observables. -/
def discrepancy (j : Fin k) (u : ℝ) (y : Fin k → ℝ) : ℝ := min 1 |y j - u|

theorem discrepancy_modulus (j : Fin k) (u : ℝ) (y z : Fin k → ℝ) :
    discrepancy j u y ≤ discrepancy j u z + 1*‖y-z‖ := by
  unfold discrepancy
  rw [one_mul]
  rcases le_total 1 |z j-u| with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
  rw [min_eq_right h]
  refine (min_le_right _ _).trans ?_
  have hh := norm_le_pi_norm (y-z) j
  rw [Pi.sub_apply,Real.norm_eq_abs] at hh
  have hp := abs_add_le (z j-u) (y j-z j)
  rw [show z j-u+(y j-z j) = y j-u by ring] at hp
  exact hp.trans (add_le_add le_rfl hh)

variable [Nonempty H]

theorem Cloud.choose_path (j : Fin k) (u : ℝ) (hT : 0 ≤ T) (hM : 0 < M)
    (hη : 0 < η) (hK : 0 < K)
    (hX : X.Bounded R D) (hs : X.Stable (fun _ => 1))
    (h0 : ∀ᵐ ω ∂X.μ 0, X.Y 0 ω = y₀)
    (hh : K + η*(T*C) < X.test (discrepancy j u) T) :
    ∃ a, Steps a ∧ (∫ t in (0:ℝ)..T, A.cost (a t)) ≤ η⁻¹ ∧
      (∫ t in (0:ℝ)..T, A.error a 0 y₀ t) ≤ M⁻¹ ∧
      K < |A.path a 0 y₀ T j - u| := by
  let P : Game A := ⟨T,M,η,1,discrepancy j u,hT,hM.le,hη.le,zero_le_one,
    fun _ => ⟨le_min zero_le_one (abs_nonneg _),min_le_left _ _⟩,discrepancy_modulus j u⟩
  obtain ⟨a,ha,hp⟩ := Cloud.select (P := P) X h0 volume (hX.averages hs volume) hh
  change K < min 1 |A.path a 0 y₀ T j-u| - M*(∫ t in (0:ℝ)..T, A.error a 0 y₀ t)
    - η*(∫ t in (0:ℝ)..T, A.cost (a t)) at hp
  have h₁ := mul_nonneg hM.le
    (intervalIntegral.integral_nonneg (μ := volume) hT (fun t _ => A.error_pos a 0 y₀ t))
  have h₂ := mul_nonneg hη.le
    (intervalIntegral.integral_nonneg (μ := volume) hT (fun t _ => A.nonneg (a t)))
  have h₃ := min_le_left (1:ℝ) |A.path a 0 y₀ T j-u|
  refine ⟨a,ha,?_,?_,?_⟩
  · rw [← one_div,le_div_iff₀ hη]
    linarith
  · rw [← one_div,le_div_iff₀ hM]
    linarith
  linarith [min_le_right (1:ℝ) |A.path a 0 y₀ T j-u|]

end Transport
end FengWangKac.Boltzmann
