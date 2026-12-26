import FengWangKac.SharpGhostMoment
import Mathlib.Analysis.MeanInequalities

/-!
# Anchored auxiliary estimates by weighted arithmetic and geometric means
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}


theorem anchored_pointwise {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hC : 0 < C)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    x ^ a * y ≤ ((1 - (r:ℝ)⁻¹) * (x + 1) + (r:ℝ)⁻¹ * (y^r / C^r)) * C := by
  have hc : 0 ≤ 1 - (r:ℝ)⁻¹ := by linarith
  have hxy : x ^ a ≤ (x + 1) ^ (1 - (r:ℝ)⁻¹) :=
    (rpow_le_rpow hx (le_add_of_nonneg_right zero_le_one) ha).trans
      (rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hd := div_nonneg hy hC.le
  have h := geom_mean_le_arith_mean2_weighted hc (by positivity : 0 ≤ (r:ℝ)⁻¹)
    (by positivity : 0 ≤ x+1) (rpow_nonneg hd (r:ℝ)) (by ring)
  rw [rpow_rpow_inv hd (by positivity),rpow_natCast,div_pow] at h
  rw [← div_le_iff₀ hC,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right hxy hd).trans h

variable [IsProbabilityMeasure ν] {g R : β → ℝ} {C : ℝ}

theorem Moment.anchor (h : Moment ν r g C) (hR : 0 ≤ᵐ[ν] R) (hi : Integrable R ν)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    Integrable (fun t => R t ^ a * g t) ν ∧
      (∫ t, R t ^ a * g t ∂ν) ≤ ((∫ t, R t ∂ν) + 1) * C := by
  rcases h.scale.eq_or_lt with he|hc
  · have hzero : (fun t => R t ^ a * g t) =ᵐ[ν] (fun _ => (0:ℝ)) := by
      filter_upwards [h.vanish hr he.symm] with t ht
      exact mul_eq_zero_of_right _ ht
    rw [integral_congr_ae hzero,← he]
    exact ⟨(integrable_const _).congr hzero.symm,by simp⟩
  have h₁ := (hi.add'' (integrable_const (μ := ν) (1:ℝ))).const_mul (1 - (r:ℝ)⁻¹)
  have h₂ := (h.integ.div_const (C^r)).const_mul (r:ℝ)⁻¹
  have hm := (h₁.add'' h₂).mul_const C
  have he := (hR.and h.pos).mono fun t ht =>
    anchored_pointwise ht.1 ht.2 hc ha hr har
  have hl : Integrable (fun t => R t ^ a * g t) ν := by
    refine hm.mono' ((hi.aemeasurable.pow_const _).mul h.meas).aestronglyMeasurable ?_
    filter_upwards [hR,h.pos,he] with t ht hu hv
    rwa [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht a) hu)]
  refine ⟨hl,(integral_mono_ae hl hm he).trans ?_⟩
  rw [integral_mul_const,integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    integral_div,integral_add hi (integrable_const _),integral_const,
    measureReal_univ_eq_one,one_smul]
  have hb := (div_le_one (pow_pos hc r)).mpr h.bound
  have hp := integral_nonneg_of_ae hR
  exact mul_le_mul_of_nonneg_right (by
    nlinarith [mul_nonneg (by positivity : 0 ≤ (r:ℝ)⁻¹) hp,
      mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (r:ℝ)⁻¹)]) hc.le

theorem Moment.first (h : Moment ν r g C) (hr : 0 < r) :
    Integrable g ν ∧ (∫ t, g t ∂ν) ≤ C := by
  have har : 0 + (r:ℝ)⁻¹ ≤ 1 := by
    rw [zero_add]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hr)
  simpa using h.anchor (R := fun _ => 0) (ae_of_all _ fun _ => le_rfl)
    (integrable_const _) le_rfl hr har

end FengWangKac.Sharp.Ghost
