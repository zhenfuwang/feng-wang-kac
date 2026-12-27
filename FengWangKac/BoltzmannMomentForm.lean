import FengWangKac.BoltzmannSplitVariance
import FengWangKac.BoltzmannSubgaussian

/-! # The second moment form, its trace and quantitative continuity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}

def HasEnergy (μ : Measure Velocity) := Integrable (fun v => ‖v‖^2) μ

def temperature (μ : Measure Velocity) := (∫ v, ‖v‖^2 ∂μ)/3

def secondForm (μ : Measure Velocity) (ξ : Velocity) := ∫ v, ⟪v,ξ⟫_ℝ^2 ∂μ

theorem LaplaceBound.finite_energy [IsProbabilityMeasure μ] (h : LaplaceBound μ τ) :
    HasEnergy μ := h.integrable_energy

theorem temperature_nonneg (μ : Measure Velocity) : 0 ≤ temperature μ :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)

theorem LaplaceBound.temperature_le [IsProbabilityMeasure μ] (h : LaplaceBound μ τ) :
    temperature μ ≤ τ := by
  unfold temperature
  linarith only [h.energy_le]

theorem secondForm_nonneg (μ : Measure Velocity) (ξ : Velocity) : 0 ≤ secondForm μ ξ :=
  integral_nonneg fun _ => sq_nonneg _

theorem inner_squared_le (v ξ : Velocity) : ⟪v,ξ⟫_ℝ^2 ≤ ‖v‖^2*‖ξ‖^2 := by
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

namespace HasEnergy

theorem integrable (h : HasEnergy μ) : Integrable (fun v => ‖v‖^2) μ := h

theorem inner_squared (h : HasEnergy μ) (ξ : Velocity) : Integrable (fun v => ⟪v,ξ⟫_ℝ^2) μ :=
  (h.integrable.mul_const (‖ξ‖^2)).mono' (by fun_prop) (ae_of_all _ fun v =>
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (inner_squared_le v ξ))

theorem second_le (h : HasEnergy μ) (ξ : Velocity) :
    secondForm μ ξ ≤ 3*temperature μ*‖ξ‖^2 := by
  refine (integral_mono (h.inner_squared ξ) (h.integrable.mul_const (‖ξ‖^2))
    (fun v => inner_squared_le v ξ)).trans_eq ?_
  rw [integral_mul_const,temperature]
  ring

theorem polar_difference (h : HasEnergy μ) (ξ η : Velocity) :
    |secondForm μ ξ - secondForm μ η| ≤ 3*temperature μ*‖ξ+η‖*‖ξ-η‖ := by
  rw [secondForm,secondForm,← integral_sub (h.inner_squared ξ) (h.inner_squared η)]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((h.inner_squared ξ).sub (h.inner_squared η)).abs
    (h.integrable.mul_const (‖ξ+η‖*‖ξ-η‖)) ?_).trans_eq ?_)
  · intro v
    simp only [Pi.sub_apply,sq_sub_sq,abs_mul]
    rw [← inner_add_right,← inner_sub_right]
    refine (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  rw [integral_mul_const,temperature]
  ring

theorem difference (h : HasEnergy μ) (ξ η : Velocity) :
    |secondForm μ ξ - secondForm μ η| ≤ 3*temperature μ*(‖ξ‖+‖η‖)*‖ξ-η‖ :=
  (h.polar_difference ξ η).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (mul_nonneg (by norm_num) (temperature_nonneg _))) (norm_nonneg _))

theorem continuous (h : HasEnergy μ) : Continuous (secondForm μ) := by
  refine continuous_iff_continuousAt.mpr fun ξ => ?_
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have he : Continuous (fun η : Velocity => 3*temperature μ*(‖η‖+‖ξ‖)*‖η-ξ‖) := by fun_prop
  refine squeeze_zero (g := fun η : Velocity => 3*temperature μ*(‖η‖+‖ξ‖)*‖η-ξ‖)
    (fun _ => norm_nonneg _) (fun η => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact h.difference η ξ
  simpa using he.tendsto ξ

end HasEnergy

end FengWangKac.Boltzmann
