import FengWangKac.BoltzmannLaplaceMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The slope at zero of a Laplace majorant controls the first moment -/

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
variable {P Q : Velocity → ℝ} {B' : ℝ}

variable [IsProbabilityMeasure μ]

theorem expected_slope {H : ℝ → ℝ} (hi : Integrable P μ) (h0 : H 0 = 1)
    (hd : HasDerivAt H A 0) (he : ∀ᶠ t in 𝓝[>] (0:ℝ),
      Expected μ (fun v => exp (t*P v)) (H t)) : (∫ v, P v ∂μ) ≤ A := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [he,self_mem_nhdsWithin] with t ht ht'
  rw [slope_def_field,sub_zero,h0,le_div_iff₀ (show 0 < t from ht'),le_sub_iff_add_le,
    mul_comm]
  have hb := integral_mono ((hi.const_mul t).add (integrable_const (1:ℝ))) ht.integrable
    (fun v => add_one_le_exp (t*P v))
  simp only [Pi.add_apply] at hb
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul] at hb
  simpa using hb.trans ht.le

theorem small_energy_parameter (B : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ 2*B*s < 1 := by
  have he : Continuous (fun s : ℝ => 2*B*s) := continuous_const.mul continuous_id
  exact Eventually.and self_mem_nhdsWithin ((he.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
    (gt_mem_nhds (by simp : 2*B*(0:ℝ) < 1)))

theorem LaplaceBound.integrable_energy (h : LaplaceBound μ B) :
    Integrable (fun v => ‖v‖^2) μ := by
  obtain ⟨s,hs,hb⟩ := (small_energy_parameter B).exists
  refine ((h.energy hs hb).integrable.const_mul s⁻¹).mono'
    (by fun_prop) (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),le_inv_mul_iff₀ hs]
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem gaussianFactor_derivative (B : ℝ) : HasDerivAt (gaussianFactor B) (3*B) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul (2*B)).const_sub 1).rpow_const
    (p := -(3/2:ℝ)) (Or.inl (by simp))
  convert h using 1
  simp only [mul_one,mul_zero,sub_zero,Real.one_rpow]
  ring

theorem LaplaceBound.energy_le (h : LaplaceBound μ B) : (∫ v, ‖v‖^2 ∂μ) ≤ 3*B := by
  refine expected_slope h.integrable_energy (by simp [gaussianFactor])
    (gaussianFactor_derivative B) ?_
  exact (small_energy_parameter B).mono fun _ hs => h.energy hs.1 hs.2

end FengWangKac.Boltzmann
