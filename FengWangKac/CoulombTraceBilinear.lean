import FengWangKac.LandauBilinear
import FengWangKac.CoulombTraceKernel
import FengWangKac.CoulombTraceTransfer

/-!
# Divergence of the convolved matrix

Polarization gives an integrable representation of each entry of the
derivative. The contraction in the first matrix index is minus twice
the Coulomb drift, also for signed densities.
-/

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

theorem coulomb_bilinear_variation (p q r : Velocity) {z : Velocity} (hz : z ≠ 0) :
    fderiv ℝ (fun x => ⟪p,coulomb x q⟫_ℝ) z r = coulombVariation p q z r := by
  simp_rw [coulomb_polarization]
  exact fderiv_polarization (landauKernel_diff _ hz) (landauKernel_diff _ hz)
    (landauKernel_diff _ hz) r

theorem coulomb_kernel_trace (q : Velocity) {z : Velocity} (hz : z ≠ 0) :
    (∑ i : Fin 3, fderiv ℝ (fun x => ⟪EuclideanSpace.single i 1,coulomb x q⟫_ℝ)
      z (EuclideanSpace.single i 1)) = -2 * coulombScalar q z := by
  simp_rw [coulomb_bilinear_variation _ _ _ hz]
  exact coulombVariation_trace q hz

variable {f : Velocity → ℝ} {K a : ℝ}

theorem FluxWeight.bilinear_variation (h : FluxWeight f K a) (v p q r : Velocity) :
    Integrable (fun w => f w * coulombVariation p q (v-w) r) ∧
    fderiv ℝ (fun x => landauBilinear f x p q) v r =
      ∫ w, f w * coulombVariation p q (v-w) r := by
  have hi (p : Velocity) :
      Integrable (fun w => f w * fderiv ℝ (landauKernel p) (v-w) r) :=
    (h.landau_derivative_integrable v p).apply_continuousLinearMap r
  have hd (p) := (h.landau_hasFDerivAt v p).differentiableAt
  have he (w) : f w * coulombVariation p q (v-w) r =
      (f w * fderiv ℝ (landauKernel (p+q)) (v-w) r -
       f w * fderiv ℝ (landauKernel p) (v-w) r -
       f w * fderiv ℝ (landauKernel q) (v-w) r) / 2 := by
    rw [coulombVariation, ← mul_div_assoc, mul_sub, mul_sub]
  simp only [he]
  refine ⟨(((hi _).sub (hi _)).sub (hi _)).div_const 2, ?_⟩
  simp_rw [h.bilinear_polarization]
  rw [fderiv_polarization (hd _) (hd _) (hd _), integral_div]
  rw [integral_sub, integral_sub (hi (p+q)) (hi p)]
  · simp only [h.landau_fderiv_apply]
  · exact (hi (p+q)).sub (hi p)
  · exact hi q

theorem FluxWeight.trace_landauBilinear (h : FluxWeight f K a) (v q : Velocity) :
    (∑ i : Fin 3, fderiv ℝ (fun x => landauBilinear f x (EuclideanSpace.single i 1) q)
      v (EuclideanSpace.single i 1)) = -2 * coulombMoment f v q := by
  let e (i : Fin 3) : Velocity := EuclideanSpace.single i 1
  have he (i) := h.bilinear_variation v (e i) q (e i)
  change (∑ i, fderiv ℝ (fun x => landauBilinear f x (e i) q) v (e i)) = _
  simp_rw [fun i => (he i).2]
  rw [← integral_finset_sum _ (fun i _ => (he i).1), coulombMoment, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_velocity_ne v] with w hw
  unfold e
  rw [← Finset.mul_sum, coulombVariation_trace q (sub_ne_zero.mpr hw), coulombScalar]
  ring

end FengWangKac
