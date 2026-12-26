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

namespace FengWangKac.SmoothProfile

private def bump : ContDiffBump (0 : Velocity) where
  rIn := 1/2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def kernel : Velocity → ℝ := bump.normed volume

theorem smooth : ContDiff ℝ ∞ kernel := bump.contDiff_normed
theorem compact : HasCompactSupport kernel := bump.hasCompactSupport_normed
theorem nonneg (v : Velocity) : 0 ≤ kernel v := bump.nonneg_normed v
theorem mass : (∫ v, kernel v) = 1 := bump.integral_normed
theorem integrable : Integrable kernel := bump.integrable_normed

theorem support (v : Velocity) (hv : v ∈ tsupport kernel) : ‖v‖ ≤ 1 := by
  have he : tsupport kernel = closedBall 0 1 := bump.tsupport_normed_eq
  rwa [he,mem_closedBall,dist_zero_right] at hv

def radius (n : ℕ) := 1 / ((n:ℝ)+1)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_le (n : ℕ) : radius n ≤ 1 :=
  div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem radius_limit : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem shift_le (n : ℕ) (v y : Velocity) (hy : ‖y‖ ≤ 1) :
    ‖v - radius n • y - v‖ ≤ radius n := by
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg (radius_pos n).le]
  exact mul_le_of_le_one_right (radius_pos n).le hy

theorem bracket_shift (n : ℕ) (v y : Velocity) (hy : ‖y‖ ≤ 1) :
    bracket (v - radius n • y) ≤ 2 * bracket v := by
  have hr := (shift_le n v y hy).trans ((radius_le n).trans (bracket_ge_one v))
  exact (bracket_le_dist_add _ v).trans (by rw [two_mul]; exact add_le_add_right hr _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Velocity → E}

def average (n : ℕ) (g : Velocity → E) (v : Velocity) : E :=
  ∫ y, kernel y • g (v - radius n • y)

theorem average_integrable (hg : Continuous g) (n : ℕ) (v : Velocity) :
    Integrable (fun y => kernel y • g (v - radius n • y)) :=
  (smooth.continuous.smul (hg.comp (continuous_const.sub (continuous_const.smul continuous_id)))).integrable_of_hasCompactSupport
    compact.smul_right

private def scaled (n : ℕ) (g : Velocity → E) (v : Velocity) := g (radius n • v)

omit [NormedSpace ℝ E] in
private theorem scaled_continuous (hg : Continuous g) (n : ℕ) : Continuous (scaled n g) :=
  hg.comp (continuous_const.smul continuous_id)

private theorem average_eq (n : ℕ) (g : Velocity → E) :
    average n g = (kernel ⋆[lsmul ℝ ℝ, volume] scaled n g) ∘
      (fun v => (radius n)⁻¹ • v) := by
  funext v
  rw [Function.comp_apply,convolution_lsmul]
  simp only [scaled,smul_sub,smul_inv_smul₀ (radius_pos n).ne',average]

theorem average_smooth (hg : Continuous g) (n : ℕ) : ContDiff ℝ ∞ (average n g) := by
  rw [average_eq]
  exact (compact.contDiff_convolution_left _ smooth (scaled_continuous hg n).locallyIntegrable).comp
    (contDiff_const.smul contDiff_id)

theorem kernel_derivative (hg : Continuous g) (n : ℕ) (v p : Velocity) :
    fderiv ℝ (average n g) v p =
      ∫ y, fderiv ℝ kernel y ((radius n)⁻¹ • p) • g (v - radius n • y) := by
  let B : E →L[ℝ] ℝ →L[ℝ] E := (lsmul ℝ ℝ).flip
  have hc : ContDiff ℝ 1 kernel := smooth.of_le (by simp)
  have hi := (scaled_continuous hg n).locallyIntegrable (μ := volume)
  have hd := compact.hasFDerivAt_convolution_right B hi hc ((radius n)⁻¹ • v)
  have h := hd.comp v ((hasFDerivAt_id (𝕜 := ℝ) v).const_smul ((radius n)⁻¹))
  rw [average_eq,← convolution_flip]
  change fderiv ℝ ((scaled n g ⋆[B, volume] kernel) ∘ (fun x => (radius n)⁻¹ • x)) v p = _
  rw [h.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,convolution_precompR_apply B hi (compact.fderiv ℝ)
    (hc.continuous_fderiv le_rfl),convolution_eq_swap]
  simp only [B, scaled, smul_sub,smul_inv_smul₀ (radius_pos n).ne',flip_apply,lsmul_apply]

theorem kernel_integrable (hg : Continuous g) (n : ℕ) (v p : Velocity) :
    Integrable (fun y => fderiv ℝ kernel y p • g (v - radius n • y)) := by
  have h := (smooth.continuous_fderiv (by simp)).clm_apply (continuous_const (y := p))
  have hc : Continuous (fun y : Velocity => g (v - radius n • y)) :=
    hg.comp (continuous_const.sub (continuous_const.smul continuous_id))
  exact (h.smul hc).integrable_of_hasCompactSupport (compact.fderiv_apply ℝ p).smul_right

end FengWangKac.SmoothProfile
