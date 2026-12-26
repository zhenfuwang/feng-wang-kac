import FengWangKac.LandauFluxEquivalenceFrame
import FengWangKac.HessianFluxRegularity
import FengWangKac.CoulombTraceScore

/-!
# From the nondivergence equation to the physical Landau flux

Write the physical flux as the convolved matrix applied to the density
gradient plus twice the density times the Coulomb drift. In its divergence
the two first-order terms cancel exactly. The point source in the
divergence of the drift gives the reaction term 8π f².
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac
open Bernstein

variable {f : Velocity → ℝ} {K a B H : ℝ}

private abbrev axis (i : Fin 3) : Velocity := EuclideanSpace.single i 1

theorem LogCurvature.massFlux_component (h : LogCurvature f H) (hw : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v) (hB : 0 ≤ B)
    (hb : ∀ w, ‖fderiv ℝ f w‖ ≤ B * exp (-a * ‖w‖ ^ 2)) (v p : Velocity) :
    ⟪p,landauMassFlux f v⟫_ℝ =
      (∑ j : Fin 3, D (EuclideanSpace.single j 1) f v *
        landauBilinear f v p (EuclideanSpace.single j 1)) + 2 * (f v * coulombMoment f v p) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [landauMassFlux, real_inner_smul_right, h.meanFlux_component hw e, sum_sub_distrib]
  simp only [e, EuclideanSpace.basisFun_apply]
  rw [hw.coulomb_score_trace hd hp hB hb, mul_sub, mul_sum]
  have he (q : Velocity) : D q f v = f v * ⟪logGradient f v,q⟫_ℝ := by
    rw [← gradient_inner, gradient_eq_density_smul_logGradient hd hp, real_inner_smul_left]
  simp only [he, mul_assoc]
  ring

private theorem D_flux_product {g k : Velocity → ℝ} {x : Velocity}
    (hg : DifferentiableAt ℝ g x) (hk : DifferentiableAt ℝ k x) (p : Velocity) :
    D p (fun y => g y * k y) x = D p g x * k x + g x * D p k x := by
  simp only [D, fderiv_fun_mul hg hk, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, smul_eq_mul]
  ring

private theorem massFlux_derivative (h : LogCurvature f H) (hw : FluxWeight f K a)
    (hf : ContDiff ℝ (1+1) f) (hp : ∀ v, 0 < f v) (hB : 0 ≤ B)
    (hb : ∀ w, ‖fderiv ℝ f w‖ ≤ B * exp (-a * ‖w‖ ^ 2)) (v p : Velocity) :
    D p (fun x => ⟪p,landauMassFlux f x⟫_ℝ) v =
      (∑ j, D p (D (axis j) f) v * landauBilinear f v p (axis j)) +
      (∑ j, D (axis j) f v * D p (fun x => landauBilinear f x p (axis j)) v) +
      2 * (D p f v * coulombMoment f v p + f v * D p (fun x => coulombMoment f x p) v) := by
  have hd := hf.differentiable (by simp)
  let F (j : Fin 3) (x : Velocity) := D (axis j) f x * landauBilinear f x p (axis j)
  let M (x : Velocity) := coulombMoment f x p
  have h₁ (j) := differentiable_direction_of_twice hf (axis j) v
  have h₂ (j) := (hw.bilinear_contDiff p (axis j)).differentiable le_rfl v
  have hF (j) : DifferentiableAt ℝ (F j) v := (h₁ j).fun_mul (h₂ j)
  have hs : DifferentiableAt ℝ (fun x => ∑ j, F j x) v :=
    DifferentiableAt.fun_sum (fun j _ => hF j)
  have hm : DifferentiableAt ℝ M v := (hw.moment_derivative_transfer hd hB hb v p).1
  have he : (fun x => ⟪p,landauMassFlux f x⟫_ℝ) =
      fun x => (∑ j, F j x) + 2 * (f x * M x) :=
    funext fun x => h.massFlux_component hw hd hp hB hb x p
  rw [he]
  have hprod := (hd v).fun_mul hm
  have hx : D p (fun x => (∑ j, F j x) + 2 * (f x * M x)) v =
      D p (fun x => ∑ j, F j x) v + 2 * D p (fun x => f x * M x) v := by
    simp only [D, fderiv_fun_add hs (hprod.const_mul (2 : ℝ)), fderiv_const_mul hprod,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hx, D_sum hF, D_flux_product (hd v) hm, ← sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  exact D_flux_product (h₁ j) (h₂ j) p

/-- Cancellation between the derivative of the diffusion matrix and
the derivative of the factor f multiplying the Coulomb drift. -/
private theorem massFlux_first_order (hw : FluxWeight f K a) (v : Velocity) :
    (∑ i, ∑ j, D (axis j) f v * D (axis i) (fun x => landauBilinear f x (axis i) (axis j)) v) =
      -2 * (∑ j, D (axis j) f v * coulombMoment f v (axis j)) := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  have he : (∑ i, D (axis i) (fun x => landauBilinear f x (axis i) (axis j)) v) =
      -2 * coulombMoment f v (axis j) := hw.trace_landauBilinear v _
  rw [he]
  ring

/-- The spatial identity uses only the velocity slice at the given time. -/
theorem LogCurvature.massFlux_divergence (h : LogCurvature f H) (hw : FluxWeight f K a)
    (hf : ContDiff ℝ (1+1) f) (hp : ∀ v, 0 < f v) (hB : 0 ≤ B)
    (hb : ∀ w, ‖fderiv ℝ f w‖ ≤ B * exp (-a * ‖w‖ ^ 2)) (v : Velocity)
    (σ : DiffusionFrame) (hσ : ∀ p, frameQuadratic σ p = landauQuadratic f v p) :
    velocityDivergence (landauMassFlux f) v = frameLaplacian σ f v + 8 * π * f v ^ 2 := by
  have ht : (∑ i, D (axis i) (fun x => coulombMoment f x (axis i)) v) = 4 * π * f v :=
    hw.coulomb_moment_trace (hf.differentiable (by simp)) hB hb v
  have hl : (∑ i, ∑ j, D (axis i) (D (axis j) f) v *
      landauBilinear f v (axis i) (axis j)) = frameLaplacian σ f v :=
    hw.frameLaplacian_expansion hf v σ hσ
  rw [velocityDivergence_components]
  change (∑ i, D (axis i) (fun x => ⟪axis i,landauMassFlux f x⟫_ℝ) v) = _
  simp_rw [massFlux_derivative h hw hf hp hB hb]
  rw [sum_add_distrib, sum_add_distrib, hl, massFlux_first_order hw, ← mul_sum,
    sum_add_distrib, ← mul_sum, ht]
  ring

/-- A classical nondivergence solution obeys the physical flux equation
at every positive time satisfying the stated Gaussian derivative bound.
No linear growth estimate on the logarithmic gradient is used. -/
theorem IsClassicalLandauSolution.flux_equation_at
    {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {t : ℝ}
    (hf : IsClassicalLandauSolution u σ) (ht : 0 < t) (hp : ∀ v, 0 < u t v)
    (h : LogCurvature (u t) H) (hw : FluxWeight (u t) K a) (hB : 0 ≤ B)
    (hb : ∀ w, ‖fderiv ℝ (u t) w‖ ≤ B * exp (-a * ‖w‖ ^ 2)) :
    LandauFluxEquationAt u t := by
  intro v
  change HasDerivAt (fun r => u r v) (velocityDivergence (landauMassFlux (u t)) v) t
  rw [h.massFlux_divergence hw (hf.space t ht) hp hB hb v (σ t v) (hf.factor t ht v),
    ← hf.equation t ht v]
  exact (hf.time t ht v).hasDerivAt

end FengWangKac
