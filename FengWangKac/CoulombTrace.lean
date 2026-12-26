import FengWangKac.CoulombTraceBilinear
import FengWangKac.CoulombTracePolar

/-!
# Coulomb distributional identities after convolution

The first divergence gives the inverse-square field. The second
divergence is the source term at coincidence, with coefficient minus
eight times pi. The identities hold pointwise for differentiable
densities with Gaussian decay of the density and its first derivative.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

private theorem sum_coulombScalar (z : Velocity) (L : Velocity →L[ℝ] ℝ) :
    (∑ i : Fin 3, coulombScalar (EuclideanSpace.single i 1) z * L (EuclideanSpace.single i 1)) =
      L z / ‖z‖ ^ 3 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (i : Fin 3) : e i = EuclideanSpace.single i 1 := EuclideanSpace.basisFun_apply _ _ _
  have hs := congrArg L (e.sum_repr' z)
  simp only [map_sum, map_smul, smul_eq_mul] at hs
  have hc (i : Fin 3) : ⟪z,e i⟫_ℝ = ⟪e i,z⟫_ℝ := real_inner_comm _ _
  simp only [← he, coulombScalar, hc, div_mul_eq_mul_div, ← Finset.sum_div, hs]

variable {f : Velocity → ℝ} {K a B : ℝ}

/-- The divergence of the convolved vector field z / |z|³. -/
theorem FluxWeight.coulomb_moment_trace (h : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hB : 0 ≤ B)
    (hb : ∀ w, ‖fderiv ℝ f w‖ ≤ B * exp (-a * ‖w‖ ^ 2)) (v : Velocity) :
    (∑ i : Fin 3, fderiv ℝ (fun x => coulombMoment f x (EuclideanSpace.single i 1)) v
      (EuclideanSpace.single i 1)) = 4 * π * f v := by
  let e (i : Fin 3) : Velocity := EuclideanSpace.single i 1
  have he (i) := (h.moment_derivative_transfer hd hB hb v (e i)).2 (e i)
  have hi (i) (_ : i ∈ Finset.univ) := (he i).1
  change (∑ i, fderiv ℝ (fun x => coulombMoment f x (e i)) v (e i)) = _
  simp_rw [fun i => (he i).2]
  rw [← integral_finset_sum _ hi]
  have hint := integrable_finset_sum _ hi
  simp only [e, sum_coulombScalar] at hint ⊢
  exact h.coulomb_radial_integral hd v hint

/-- Coordinate version with the order of the scalar factors made explicit. -/
theorem FluxWeight.coulomb_distribution (h : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hB : 0 ≤ B)
    (hb : ∀ w, ‖fderiv ℝ f w‖ ≤ B * exp (-a * ‖w‖ ^ 2)) (v : Velocity) :
    (∑ i : Fin 3, fderiv ℝ (fun x : Velocity => ∫ w : Velocity,
      (x i - w i) / ‖x-w‖ ^ 3 * f w) v (EuclideanSpace.single i 1)) = 4 * π * f v := by
  simpa [coulombMoment, coulombScalar, EuclideanSpace.inner_single_right] using
    h.coulomb_moment_trace hd hB hb v

/-- The matrix identity div div A[f] = -8π f in the Landau equation. -/
theorem FluxWeight.landau_double_trace (h : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hB : 0 ≤ B)
    (hb : ∀ w, ‖fderiv ℝ f w‖ ≤ B * exp (-a * ‖w‖ ^ 2)) (v : Velocity) :
    (∑ j : Fin 3, fderiv ℝ (fun y => ∑ i : Fin 3,
      fderiv ℝ (fun x => landauBilinear f x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) y (EuclideanSpace.single i 1)) v
          (EuclideanSpace.single j 1)) = -8 * π * f v := by
  have hm (p) := (h.moment_derivative_transfer hd hB hb v p).1
  simp_rw [h.trace_landauBilinear, fderiv_const_mul (hm _), ContinuousLinearMap.smul_apply,
    smul_eq_mul, ← Finset.mul_sum, h.coulomb_moment_trace hd hB hb]
  ring

end FengWangKac
