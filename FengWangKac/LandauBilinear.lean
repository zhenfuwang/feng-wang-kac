import FengWangKac.LandauDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Regularity of the convolved bilinear form

Polarization applies to signed weights. The norm of the derivative of
the Coulomb form has an integrable singularity. Its translated
majorant has constant integral, which gives continuity of the derivative.
-/

noncomputable section
open MeasureTheory Real Filter
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac

variable {f : Velocity → ℝ} {a K : ℝ}

def landauBilinear (f : Velocity → ℝ) (v p q : Velocity) :=
  ∫ w, ⟪p, coulomb (v-w) q⟫_ℝ * f w

theorem coulomb_linearMap_apply (z : Velocity) :
    ∃ A : Velocity →ₗ[ℝ] Velocity, ∀ p, A p = coulomb z p := by
  refine ⟨⟨⟨coulomb z, ?_⟩, ?_⟩, fun p => rfl⟩
  · intro p q
    simp only [coulomb, inner_add_right, add_div]
    module
  · intro r p
    change coulomb z (r • p) = r • coulomb z p
    simp only [coulomb, real_inner_smul_right]
    module

theorem coulomb_polarization (z p q : Velocity) :
    ⟪p, coulomb z q⟫_ℝ =
      (landauKernel (p+q) z - landauKernel p z - landauKernel q z) / 2 := by
  obtain ⟨A,hA⟩ := coulomb_linearMap_apply z
  have he : coulomb z (p+q) = coulomb z p + coulomb z q := by
    simp only [← hA, map_add]
  simp only [landauKernel, he, inner_add_right, inner_add_left]
  linarith only [coulomb_symmetric z p q, real_inner_comm q (coulomb z p)]

private theorem kernel_product (v p q w : Velocity) :
    ⟪p, coulomb (v-w) q⟫_ℝ * f w =
    (⟪p+q,coulomb (v-w) (p+q)⟫_ℝ * f w -
      ⟪p,coulomb (v-w) p⟫_ℝ * f w - ⟪q,coulomb (v-w) q⟫_ℝ * f w) / 2 := by
  rw [coulomb_polarization]
  unfold landauKernel
  ring

theorem FluxWeight.bilinear_integrable (h : FluxWeight f K a) (v p q : Velocity) :
    Integrable (fun w => ⟪p,coulomb (v-w) q⟫_ℝ * f w) := by
  simp only [kernel_product (f := f) v p q]
  exact (((h.landau_integrable v (p+q)).sub (h.landau_integrable v p)).sub
    (h.landau_integrable v q)).div_const 2

theorem FluxWeight.bilinear_polarization (h : FluxWeight f K a) (v p q : Velocity) :
    landauBilinear f v p q =
      (landauQuadratic f v (p+q) - landauQuadratic f v p - landauQuadratic f v q) / 2 := by
  have hi := h.landau_integrable v
  simp only [landauBilinear, kernel_product (f := f) v p q, integral_div, landauQuadratic]
  have hd : Integrable (fun w => ⟪p+q,coulomb (v-w) (p+q)⟫_ℝ * f w -
      ⟪p,coulomb (v-w) p⟫_ℝ * f w) := (hi (p+q)).sub (hi p)
  rw [integral_sub hd (hi q), integral_sub (hi (p+q)) (hi p)]

private theorem smooth_landauKernel (p : Velocity) {z : Velocity} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (landauKernel p) z := by
  have hi : ContDiffAt ℝ 1 (fun z : Velocity => z) z := contDiffAt_id
  have hn := hi.norm ℝ hz
  have hc : ContDiffAt ℝ 1 (fun _ : Velocity => p) z := contDiffAt_const
  have h₀ := norm_ne_zero_iff.mpr hz
  exact hc.inner ℝ ((hn.inv h₀).smul
    (hc.sub (((hi.inner ℝ hc).div (hn.pow 2) (pow_ne_zero _ h₀)).smul hi)))

theorem FluxWeight.landau_contDiff (h : FluxWeight f K a) (p : Velocity) :
    ContDiff ℝ 1 (fun v => landauQuadratic f v p) := by
  let D := fun x => landauIntegrandDerivative f x p
  have hi (x) : Integrable (D x) := h.landau_derivative_integrable x p
  have he : fderiv ℝ (fun v => landauQuadratic f v p) = fun x => ∫ w, D x w :=
    funext fun x => (h.landau_hasFDerivAt x p).fderiv
  rw [contDiff_one_iff_fderiv, he, continuous_iff_continuousAt]
  refine ⟨fun x => (h.landau_hasFDerivAt x p).differentiableAt, fun v => ?_⟩
  let R (x w : Velocity) := ‖D x w - D v w‖
  let C := 40 * K * ‖p‖ ^ 2
  let Z (x w : Velocity) := C * (fluxEnvelope a x w + fluxEnvelope a v w)
  have henv := fluxEnvelope_integrable h.pos
  have hb (x : Velocity) : ∀ᵐ w ∂volume, ‖D x w‖ ≤ C * fluxEnvelope a x w := by
    filter_upwards [h.landau_derivative_majorant x p] with w hw
    refine hw.trans (mul_le_mul_of_nonneg_right ?_ (fluxEnvelope_nonneg _ _ _))
    exact mul_le_mul_of_nonneg_right (div_le_self (mul_nonneg (by norm_num) h.nonneg)
      (one_le_pow₀ (bracket_ge_one x))) (sq_nonneg _)
  have hr : Tendsto (fun x => ∫ w, R x w) (𝓝 v) (𝓝 0) := by
    refine integral_zero_of_moving_bound R Z v (fun x => ((hi x).sub (hi v)).norm)
      (fun x => ((henv x).add (henv v)).const_mul C) ?_ ?_ ?_ ?_
    · intro x
      unfold Z
      rw [integral_const_mul, integral_const_mul, integral_add (henv x) (henv v),
        integral_add (henv v) (henv v), integral_fluxEnvelope h.pos x, integral_fluxEnvelope h.pos v]
    · intro x
      filter_upwards [hb x,hb v] with w hx hv
      unfold Z
      rw [mul_add]
      exact ⟨norm_nonneg _, (norm_sub_le _ _).trans (add_le_add hx hv)⟩
    · filter_upwards [ae_velocity_ne v] with w hw
      have hc := ((smooth_landauKernel p (sub_ne_zero.mpr hw)).fderiv_right (m := 0) (by simp)).continuousAt
      have ht : ContinuousAt (fun x => D x w) v :=
        continuousAt_const.smul (hc.comp (f := fun x : Velocity => x - w)
          (continuousAt_id.sub continuousAt_const))
      simpa using (ht.tendsto.sub (tendsto_const_nhds (x := D v w))).norm
    · filter_upwards [ae_continuousAt_fluxEnvelope a v] with w hw
      exact continuousAt_const.mul (hw.add continuousAt_const)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) hr
  rw [← integral_sub (hi x) (hi v)]
  exact norm_integral_le_integral_norm _

theorem FluxWeight.bilinear_contDiff (h : FluxWeight f K a) (p q : Velocity) :
    ContDiff ℝ 1 (fun v => landauBilinear f v p q) := by
  simp only [h.bilinear_polarization]
  exact (((h.landau_contDiff _).sub (h.landau_contDiff _)).sub (h.landau_contDiff _)).div_const 2

end FengWangKac
