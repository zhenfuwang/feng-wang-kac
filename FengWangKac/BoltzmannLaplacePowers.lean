import FengWangKac.BoltzmannMomentForm
import FengWangKac.BoltzmannLaplaceMoment

/-! # Uniform polynomial moments from the Laplace bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

def momentBound (τ : ℝ) (k : ℕ) :=
  ((k.factorial : ℝ) * exp (τ+1)) * gaussianFactor τ (1/(4*(τ+1)))

theorem LaplaceBound.nonnegative [IsProbabilityMeasure μ] (h : LaplaceBound μ τ) :
    0 ≤ τ := (temperature_nonneg μ).trans h.temperature_le

theorem LaplaceBound.powers [IsProbabilityMeasure μ] (h : LaplaceBound μ τ) (k : ℕ) :
    Expected μ (fun v => ‖v‖^k) (momentBound τ k) := by
  have ht := h.nonnegative
  have hs : 0 < 1/(4*(τ+1)) := by positivity
  have hb : 2*τ*(1/(4*(τ+1))) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  refine ((h.energy hs hb).scale (show 0 ≤ (k.factorial : ℝ)*exp (τ+1) by positivity)).mono
    (by fun_prop) (fun _ => by positivity) (fun v => ?_)
  rw [mul_assoc,← exp_add,mul_comm (k.factorial : ℝ)]
  refine ((div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
    (Real.pow_div_factorial_le_exp ‖v‖ (norm_nonneg v) k)).trans ?_
  gcongr
  rw [one_div,inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖v‖-2*(τ+1))]

theorem momentBound_nonneg [IsProbabilityMeasure μ] (h : LaplaceBound μ τ) (k : ℕ) :
    0 ≤ momentBound τ k :=
  (integral_nonneg (μ := μ) (fun v => pow_nonneg (norm_nonneg v) k)).trans (h.powers k).le

end FengWangKac.Boltzmann
