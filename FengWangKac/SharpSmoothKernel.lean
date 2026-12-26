import FengWangKac.Flux
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Smoothing at a fixed scale on velocity space

Write the convolution in the coordinates of a fixed unit-mass bump.
Its support is independent of the scale. Differentiating the kernel
does not require differentiating the function being averaged.
-/

noncomputable section
open MeasureTheory Real Filter Metric ContinuousLinearMap
open scoped ContDiff Topology Convolution

namespace FengWangKac.Sharp

private def bump : ContDiffBump (0 : Velocity) where
  rIn := 1/4
  rOut := 1/2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def kernel : Velocity → ℝ := bump.normed volume

theorem kernel_smooth : ContDiff ℝ ∞ kernel := bump.contDiff_normed
theorem kernel_compact : HasCompactSupport kernel := bump.hasCompactSupport_normed
theorem kernel_nonneg (v : Velocity) : 0 ≤ kernel v := bump.nonneg_normed v
theorem kernel_mass : (∫ v, kernel v) = 1 := bump.integral_normed
theorem kernel_integrable : Integrable kernel := bump.integrable_normed

theorem kernel_support (v : Velocity) (hv : v ∈ tsupport kernel) : ‖v‖ ≤ 1 := by
  have he : tsupport kernel = closedBall 0 (1/2) := bump.tsupport_normed_eq
  rw [he,mem_closedBall,dist_zero_right] at hv
  exact hv.trans (by norm_num)

theorem kernel_even (v : Velocity) : kernel (-v) = kernel v :=
  bump.normed_neg v

variable {h : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Velocity → E}

def smooth (h : ℝ) (g : Velocity → E) (v : Velocity) : E :=
  ∫ y, kernel y • g (v - h • y)

theorem shift_le (hh : 0 < h) (v y : Velocity) (hy : ‖y‖ ≤ 1) :
    ‖v - h • y - v‖ ≤ h := by
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg hh.le]
  exact mul_le_of_le_one_right hh.le hy

theorem bracket_shift (hh : 0 < h) (hh' : h ≤ 1) (v y : Velocity) (hy : ‖y‖ ≤ 1) :
    bracket (v - h • y) ≤ 2 * bracket v := by
  have hr := (shift_le hh v y hy).trans (hh'.trans (bracket_ge_one v))
  exact (bracket_le_dist_add _ v).trans (by rw [two_mul]; exact add_le_add_right hr _)

theorem smooth_integrable (hg : Continuous g) (h : ℝ) (v : Velocity) :
    Integrable (fun y => kernel y • g (v - h • y)) :=
  (kernel_smooth.continuous.smul (hg.comp (continuous_const.sub (continuous_const.smul continuous_id)))).integrable_of_hasCompactSupport
    kernel_compact.smul_right

private def scaled (h : ℝ) (g : Velocity → E) (v : Velocity) := g (h • v)

omit [NormedSpace ℝ E] in
private theorem scaled_continuous (hg : Continuous g) (h : ℝ) : Continuous (scaled h g) :=
  hg.comp (continuous_const.smul continuous_id)

private theorem smooth_eq (hh : 0 < h) (g : Velocity → E) :
    smooth h g = (kernel ⋆[lsmul ℝ ℝ, volume] scaled h g) ∘
      (fun v => h⁻¹ • v) := by
  funext v
  rw [Function.comp_apply,convolution_lsmul]
  simp only [scaled,smul_sub,smul_inv_smul₀ hh.ne',smooth]

theorem smooth_contDiff (hg : Continuous g) (hh : 0 < h) : ContDiff ℝ ∞ (smooth h g) := by
  rw [smooth_eq hh]
  exact (kernel_compact.contDiff_convolution_left _ kernel_smooth (scaled_continuous hg h).locallyIntegrable).comp
    (contDiff_const.smul contDiff_id)

theorem kernel_derivative (hg : Continuous g) (hh : 0 < h) (v p : Velocity) :
    fderiv ℝ (smooth h g) v p =
      ∫ y, fderiv ℝ kernel y (h⁻¹ • p) • g (v - h • y) := by
  let B : E →L[ℝ] ℝ →L[ℝ] E := (lsmul ℝ ℝ).flip
  have hc : ContDiff ℝ 1 kernel := kernel_smooth.of_le (by simp)
  have hi := (scaled_continuous hg h).locallyIntegrable (μ := volume)
  have hd := kernel_compact.hasFDerivAt_convolution_right B hi hc (h⁻¹ • v)
  have hx := hd.comp v ((hasFDerivAt_id (𝕜 := ℝ) v).const_smul (h⁻¹))
  rw [smooth_eq hh,← convolution_flip]
  change fderiv ℝ ((scaled h g ⋆[B, volume] kernel) ∘ (fun x => h⁻¹ • x)) v p = _
  rw [hx.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,convolution_precompR_apply B hi (kernel_compact.fderiv ℝ)
    (hc.continuous_fderiv le_rfl),convolution_eq_swap]
  simp only [B, scaled, smul_sub,smul_inv_smul₀ hh.ne',flip_apply,lsmul_apply]

theorem kernel_derivative_integrable (hg : Continuous g) (h : ℝ) (v p : Velocity) :
    Integrable (fun y => fderiv ℝ kernel y p • g (v - h • y)) := by
  have hd := (kernel_smooth.continuous_fderiv (by simp)).clm_apply (continuous_const (y := p))
  have hc : Continuous (fun y : Velocity => g (v - h • y)) :=
    hg.comp (continuous_const.sub (continuous_const.smul continuous_id))
  exact (hd.smul hc).integrable_of_hasCompactSupport (kernel_compact.fderiv_apply ℝ p).smul_right

end FengWangKac.Sharp
