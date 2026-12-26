import FengWangKac.SharpPairSum
import FengWangKac.SharpPairExceptional

/-!
# The pair entropy bound

The universal coefficient depends only on the reciprocal moment exponent.
The likelihood and the number of labels enter through the explicit
fourth power and inverse square factors.
-/

noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace FengWangKac.Sharp.Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {a : α → ℝ} {b : α × α → ℝ} {m A θ : ℝ}


def pairCoefficient (θ : ℝ) := 1024000362 + 480000000 * ∑' j, decay θ j

theorem pairCoefficient_pos (θ : ℝ) : 0 < pairCoefficient θ :=
  add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (tsum_nonneg (decay_nonneg θ)))

theorem Data.bound (d : Data μ a b m A θ) :
    (∫ z, info a b z ∂μ.prod μ) ≤ pairCoefficient θ * A^4 / m^2 := by
  have h := cover d.meas_bad d.int_info d.int_info_nonneg d.info_swap
  have hm := d.count
  rw [le_div_iff₀ (by positivity)]
  unfold pairCoefficient
  have h₁ := d.box_entropy
  unfold box at h₁
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg m), h₁, d.bad_entropy]

theorem pair_bound (_hθ : θ ∈ Ioc (0:ℝ) (1/2)) :
    ∃ C > (0:ℝ), ∀ {β : Type*} [MeasurableSpace β] {ν : Measure β}
      [IsProbabilityMeasure ν] {a : β → ℝ} {b : β × β → ℝ} {m A : ℝ},
      Data ν a b m A θ → (∫ z, info a b z ∂ν.prod ν) ≤ C * A^4 / m^2 :=
  ⟨pairCoefficient θ,pairCoefficient_pos θ,fun d => d.bound⟩

end FengWangKac.Sharp.Pair
