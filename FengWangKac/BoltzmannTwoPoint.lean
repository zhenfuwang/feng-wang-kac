import FengWangKac.BoltzmannDoubleStat
import FengWangKac.BoltzmannPool

/-! # Two-point laws and the rank-one sign kernel -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

namespace TwoPoint

variable [MeasurableSingletonClass α] {u v : α}

def coin (u v : α) : Measure α := (2:ℝ≥0∞)⁻¹ • (Measure.dirac u + Measure.dirac v)

instance (u v : α) : IsProbabilityMeasure (coin u v) where
  measure_univ := by
    simp only [coin,Measure.smul_apply,Measure.add_apply,measure_univ,smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

open scoped Classical in
def bit (u x : α) := if x = u then (1:ℝ) else -1

theorem bit_meas (u : α) : Measurable (bit u) := by
  classical
  exact measurable_const.ite (measurableSet_singleton u) measurable_const

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
@[simp] theorem bit_sq (u x : α) : bit u x ^ 2 = 1 := by
  unfold bit
  split <;> norm_num

theorem bit_mean (huv : u ≠ v) : (∫ x, bit u x ∂coin u v) = 0 := by
  have hi (x : α) : Integrable (bit u) (Measure.dirac x) := integrable_dirac (by finiteness)
  rw [coin,integral_smul_measure,integral_add_measure (hi u) (hi v),
    integral_dirac,integral_dirac]
  simp [bit,huv.symm]

def kernel (u : α) (z : α × α) := bit u z.1 * bit u z.2

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
@[simp] theorem kernel_sq (u : α) (z : α × α) : kernel u z ^ 2 = 1 := by
  simp [kernel,mul_pow]

theorem centered (huv : u ≠ v) : Centered (coin u v) (kernel u) where
  measurable := ((bit_meas u).comp measurable_fst).mul ((bit_meas u).comp measurable_snd)
  symmetry := fun _ _ => mul_comm _ _
  row := ae_of_all _ fun x => by simp [kernel,integral_const_mul,bit_mean huv]

end TwoPoint

end FengWangKac.Boltzmann.Sums
