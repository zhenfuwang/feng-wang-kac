import FengWangKac.CoulombTrace

/-!
# The score term in the Coulomb flux

Transfer the derivative of the matrix coefficient to the density and
replace the ordinary derivative by density times score. This identifies
the drift term in the divergence formulation of the Landau equation.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {K a B G : ℝ}

theorem FluxWeight.bilinear_transfer (h : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hB : 0 ≤ B)
    (hb : ∀ w, ‖fderiv ℝ f w‖ ≤ B * exp (-a * ‖w‖ ^ 2)) (v p q r : Velocity) :
    fderiv ℝ (fun x => landauBilinear f x p q) v r =
      landauBilinear (fun w => fderiv ℝ f w r) v p q := by
  have ha := h.pos
  have hg : FluxWeight (fun w => fderiv ℝ f w r)
      (B * ‖r‖ * exp (a/3) / (a/3)) (2 * (a/3)) := by
    refine FluxWeight.of_gaussian
      ((measurable_fderiv ℝ f).aestronglyMeasurable.apply_continuousLinearMap r)
      (by positivity) (by positivity) ?_
    filter_upwards with w
    rw [show 3 * (a/3) = a by ring, mul_right_comm B]
    exact ((fderiv ℝ f w).le_opNorm r).trans (mul_le_mul_of_nonneg_right (hb w) (norm_nonneg _))
  have he (s) := (h.landau_hasFDerivAt v s).differentiableAt
  simp only [h.bilinear_polarization, hg.bilinear_polarization]
  rw [fderiv_polarization (he _) (he _) (he _)]
  simp only [h.landau_derivative_transfer hd hB hb]

theorem FluxWeight.coulomb_score_trace (h : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hp : ∀ w, 0 < f w) (hB : 0 ≤ B)
    (hb : ∀ w, ‖fderiv ℝ f w‖ ≤ B * exp (-a * ‖w‖ ^ 2)) (v p : Velocity) :
    (∑ i : Fin 3, landauBilinear
      (fun w => ⟪logGradient f w,EuclideanSpace.single i 1⟫_ℝ * f w)
      v p (EuclideanSpace.single i 1)) = -2 * coulombMoment f v p := by
  have he (w r : Velocity) : fderiv ℝ f w r = ⟪logGradient f w,r⟫_ℝ * f w := by
    have h₁ : ⟪gradient f w,r⟫_ℝ = fderiv ℝ f w r := by rw [gradient, toDual_symm_apply]
    rw [← h₁, gradient_eq_density_smul_logGradient hd hp, real_inner_smul_left, mul_comm]
  have hs (g : Velocity → ℝ) (q : Velocity) : landauBilinear g v q p = landauBilinear g v p q := by
    simp only [landauBilinear, coulomb_symmetric _ q p, real_inner_comm p (coulomb _ q)]
  rw [← h.trace_landauBilinear]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.bilinear_transfer hd hB hb, hs]
  simp only [he]

/-- The distributional source term with the score bound in place of a
separate Gaussian derivative hypothesis. -/
theorem FluxWeight.coulomb_distribution_of_score (h : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hp : ∀ w, 0 < f w) (hG : 0 ≤ G)
    (hg : ∀ w, ‖logGradient f w‖ ≤ G * bracket w) (v : Velocity) :
    (∑ i : Fin 3, fderiv ℝ (fun x : Velocity => ∫ w : Velocity,
      (x i - w i) / ‖x-w‖ ^ 3 * f w) v (EuclideanSpace.single i 1)) = 4 * π * f v :=
  h.coulomb_distribution hd (mul_nonneg hG h.nonneg) (h.gaussian_derivative hd hp hG hg) v

end FengWangKac
