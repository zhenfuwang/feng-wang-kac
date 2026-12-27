import FengWangKac.BoltzmannPowerFlux
import Mathlib.MeasureTheory.Integral.Prod

/-! # L¹ estimates for two densities that may vanish -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}

theorem gap_linear {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : y = 0 → x = 0) (d : ℝ) :
    2*d*|x-y| ≤ 2*d^2*(x+y) + ell x y := by
  have he : |x-y| = |√x-√y| * (√x+√y) := by
    rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg x) (sqrt_nonneg y)),← abs_mul,
      show (√x-√y)*(√x+√y) = (√x)^2 - (√y)^2 by ring,sq_sqrt hx,sq_sqrt hy]
  have hh := gap_le hx hy hz
  have hp : (√x + √y)^2 ≤ 2*(x+y) := by
    nlinarith only [sq_sqrt hx,sq_sqrt hy,sq_nonneg (√x - √y)]
  rw [he]
  have h := sq_nonneg (d * (√x + √y) - |√x - √y|)
  rw [sub_sq,mul_pow,sq_abs] at h
  unfold rootGap at hh
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg d),hh,h]

theorem integrated_gap (hu : Integrable u μ) (hv : Integrable v μ)
    (h₀ : ∀ᵐ z ∂μ, 0 ≤ u z) (h₁ : ∀ᵐ z ∂μ, 0 ≤ v z)
    (hz : ∀ᵐ z ∂μ, v z = 0 → u z = 0)
    (hi : Integrable (fun z => ell (u z) (v z)) μ) :
    Integrable (fun z => rootGap (u z) (v z)) μ ∧
      (∫ z, rootGap (u z) (v z) ∂μ) ≤ ∫ z, ell (u z) (v z) ∂μ := by
  have hm : AEStronglyMeasurable (fun z => rootGap (u z) (v z)) μ :=
    ((hu.aemeasurable.sqrt.sub hv.aemeasurable.sqrt).pow_const 2).aestronglyMeasurable
  have h : ∀ᵐ z ∂μ, rootGap (u z) (v z) ≤ ell (u z) (v z) := by
    filter_upwards [h₀,h₁,hz] with z hx hy he using gap_le hx hy he
  have hr := hi.mono' hm (h.mono fun z he => (Real.norm_of_nonneg (gap_nonneg _ _)).le.trans he)
  exact ⟨hr,integral_mono_ae hr hi h⟩

theorem variation_square (hu : Integrable u μ) (hv : Integrable v μ)
    (h₀ : ∀ᵐ z ∂μ, 0 ≤ u z) (h₁ : ∀ᵐ z ∂μ, 0 ≤ v z)
    (hz : ∀ᵐ z ∂μ, v z = 0 → u z = 0)
    (mu : (∫ z, u z ∂μ) = 1) (mv : (∫ z, v z ∂μ) = 1)
    (hi : Integrable (fun z => ell (u z) (v z)) μ) :
    (∫ z, |u z - v z| ∂μ)^2 ≤ 4 * ∫ z, ell (u z) (v z) ∂μ := by
  let d := (∫ z, |u z - v z| ∂μ)/4
  have h : (∫ z, 2*d*|u z - v z| ∂μ) ≤
      ∫ z, 2*d^2*(u z+v z) + ell (u z) (v z) ∂μ := by
    refine integral_mono_ae ((hu.sub' hv).abs.const_mul _) (((hu.add'' hv).const_mul _).add hi) ?_
    filter_upwards [h₀,h₁,hz] with z hx hy he using gap_linear hx hy he d
  rw [integral_add ((hu.add'' hv).const_mul _) hi,integral_const_mul,integral_const_mul,
    integral_add hu hv,mu,mv] at h
  unfold d at h
  linarith only [h]

end FengWangKac.Boltzmann
