import FengWangKac.BoltzmannHalfAngle
import FengWangKac.BoltzmannExpected
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Uniform translated moments for very soft powers -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums

def localPower (γ : ℝ) (z : Velocity) :=
  (Iio 1).indicator (fun r : ℝ => r ^ γ) ‖z‖

theorem localPower_nonneg (γ : ℝ) (z : Velocity) : 0 ≤ localPower γ z := by
  by_cases h : ‖z‖ ∈ Iio (1:ℝ)
  · rw [localPower,indicator_of_mem h]
    positivity
  rw [localPower,indicator_of_notMem h]

theorem VerySoft.localPower_integrable (hγ : VerySoft γ) : Integrable (localPower γ) := by
  let g := (Iio 1).indicator (fun r : ℝ => r ^ γ)
  change Integrable (fun z : Velocity => g ‖z‖)
  rw [integrable_fun_norm_addHaar]
  have hi : IntegrableOn (fun r : ℝ => r ^ (2+γ)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith [hγ.1])
  refine (hi.integrable_indicator measurableSet_Ioo).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  by_cases h : r < 1
  · simp only [indicator_of_mem (show r ∈ Ioo 0 1 from ⟨hr',h⟩),g,
      indicator_of_mem (show r ∈ Iio 1 from h),smul_eq_mul,Velocity,finrank_euclideanSpace_fin,
      Nat.reduceSub,Real.rpow_add hr',Real.rpow_two]
  · simp [g,h]

theorem powerLaw_expected {F : Velocity → ℝ} :
    Expected (powerLaw γ) F C ↔
      Expected volume (fun z => ‖z‖ ^ γ * F z) C := by
  have hm : Measurable (fun z : Velocity => ENNReal.ofReal (‖z‖ ^ γ)) := by fun_prop
  have hf : ∀ᵐ z : Velocity ∂volume, ENNReal.ofReal (‖z‖ ^ γ) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : Integrable F (powerLaw γ) ↔ Integrable (fun z => ‖z‖ ^ γ * F z) := by
    rw [powerLaw,integrable_withDensity_iff_integrable_smul' hm hf]
    simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),smul_eq_mul]
  have hi : (∫ z, F z ∂powerLaw γ) = ∫ z, ‖z‖ ^ γ * F z := by
    rw [powerLaw,integral_withDensity_eq_integral_toReal_smul hm hf]
    simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),smul_eq_mul]
  exact ⟨fun h => ⟨he.mp h.integrable,hi.symm.trans_le h.le⟩,
    fun h => ⟨he.mpr h.integrable,hi.trans_le h.le⟩⟩

def momentCost (γ C M : ℝ) := 2*C * (∫ z, localPower γ z) + 2*M

theorem momentCost_nonneg (γ : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) : 0 ≤ momentCost γ C M :=
  add_nonneg (mul_nonneg (by positivity) (integral_nonneg (localPower_nonneg γ))) (by positivity)

theorem VerySoft.translated (hγ : VerySoft γ) (v : Velocity) (hf : Measurable f)
    (hp : ∀ y, 0 ≤ f y) (hb : ∀ y, f y ≤ C) (hi : Expected volume f M) :
    Expected (powerLaw γ) (fun z => (1+‖z‖^2) * f (v-z)) (momentCost γ C M) := by
  have hC := (hp 0).trans (hb 0)
  have ha : Expected volume (localPower γ) (∫ z, localPower γ z) :=
    ⟨hγ.localPower_integrable,le_rfl⟩
  have hd : Expected volume (fun z => f (v-z)) M :=
    ⟨(integrable_comp_sub_left _ v).mpr hi.integrable,by rw [integral_sub_left_eq_self]; exact hi.le⟩
  rw [powerLaw_expected]
  refine ((ha.scale (show 0 ≤ 2*C by positivity)).add (hd.scale zero_le_two)).mono
    (by fun_prop) (fun z => by have := hp (v-z); positivity) ?_
  intro z
  have hz := hp (v-z)
  by_cases h : ‖z‖ < 1
  · rw [localPower,indicator_of_mem (show ‖z‖ ∈ Iio 1 from h),mul_comm (2*C),← mul_assoc]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (by nlinarith [norm_nonneg z] : 1+‖z‖^2 ≤ 2) (hb _) hz zero_le_two)
      (by positivity)
  have h1 := le_of_not_gt h
  have hs : ‖z‖ ^ γ * (1 + ‖z‖ ^ 2) ≤ 2 := by
    have he : ‖z‖ ^ γ * ‖z‖ ^ 2 ≤ 1 := by
      rw [← Real.rpow_two,← Real.rpow_add (zero_lt_one.trans_le h1)]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [hγ.2])
    have hl := Real.rpow_le_one_of_one_le_of_nonpos h1 (show γ ≤ 0 by linarith [hγ.2])
    nlinarith
  rw [← mul_assoc]
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (localPower_nonneg _ _))
    (mul_le_mul_of_nonneg_right hs hz)

theorem spinLaw_expected (γ s : ℝ) (hf : Measurable f)
    (hi : Expected (powerLaw γ) f M) :
    Expected (spinLaw γ) (fun x => f (spoke x s)) M :=
  ⟨((spinLaw_preserving γ s).integrable_comp hf.aestronglyMeasurable).mpr hi.integrable,
    (integral_preserving (spinLaw_preserving γ s) hf.aestronglyMeasurable).trans_le hi.le⟩

def spinWeight (x : Spin) := 1 + x.1^2

theorem spinWeight_one (x : Spin) : 1 ≤ spinWeight x := le_add_of_nonneg_right (sq_nonneg _)

theorem spinWeight_abs (x : Spin) : |x.1| ≤ spinWeight x := by
  unfold spinWeight
  nlinarith [sq_abs x.1,sq_nonneg (|x.1|-1)]

theorem VerySoft.spin_moment (hγ : VerySoft γ) (v : Velocity) (hf : Measurable f)
    (hp : ∀ y, 0 ≤ f y) (hb : ∀ y, f y ≤ C) (hi : Expected volume f M) :
    Expected (spinLaw γ) (fun x => spinWeight x * f (partner v x)) (momentCost γ C M) := by
  simpa only [spoke_norm,sq_abs,spinWeight,partner] using
    spinLaw_expected γ 0 (by fun_prop) (hγ.translated v hf hp hb hi)

end FengWangKac.Boltzmann
