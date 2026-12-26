import FengWangKac.ReferenceEvolution
import FengWangKac.FluxSplit
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integrating the divergence of the Landau flux

The argument is componentwise integration by parts against the constant one.
Quadratic Gaussian domination makes the vector field and its derivative
integrable, with common bounds for families of densities. No normalization
of the density is used.
-/

noncomputable section
open MeasureTheory Real Finset InnerProductSpace

namespace FengWangKac

variable {X : Velocity → Velocity}

private theorem divergence_coordinate (h : Differentiable ℝ X) (v : Velocity) (k : Fin 3) :
    gradient (fun w => X w k) v k = fderiv ℝ X v (EuclideanSpace.single k 1) k := by
  let P := EuclideanSpace.proj (𝕜 := ℝ) k
  have he : fderiv ℝ (fun w => X w k) v = P.comp (fderiv ℝ X v) :=
    (P.hasFDerivAt.comp v (h v).hasFDerivAt).fderiv
  have hi := EuclideanSpace.inner_single_right k (1 : ℝ) (gradient (fun w => X w k) v)
  rw [gradient, he] at hi ⊢
  simpa only [toDual_symm_apply, ContinuousLinearMap.comp_apply, star_trivial,
    one_mul, P] using hi.symm

/-- Integration by parts on all of velocity space. -/
theorem integral_velocityDivergence (hd : Differentiable ℝ X)
    (hi : Integrable X) (hd' : Integrable (fun v => ‖fderiv ℝ X v‖)) :
    Integrable (velocityDivergence X) ∧ (∫ v, velocityDivergence X v) = 0 := by
  let Y (k : Fin 3) (v : Velocity) := fderiv ℝ X v (EuclideanSpace.single k 1) k
  have iy : ∀ k ∈ univ, Integrable (Y k) := by
    intro k _
    have hm : Continuous (fun L : Velocity →L[ℝ] Velocity =>
        L (EuclideanSpace.single k 1) k) :=
      (PiLp.continuous_apply 2 _ k).comp (continuous_id.clm_apply continuous_const)
    refine hd'.mono' (hm.measurable.comp (measurable_fderiv ℝ X)).aestronglyMeasurable ?_
    filter_upwards with v
    refine (PiLp.norm_apply_le (fderiv ℝ X v (EuclideanSpace.single k 1)) k).trans ?_
    simpa using (fderiv ℝ X v).le_opNorm (EuclideanSpace.single k (1 : ℝ))
  have hy (k : Fin 3) : (∫ v, Y k v) = 0 := by
    let P := EuclideanSpace.proj (𝕜 := ℝ) k
    have ip := P.integrable_comp hi
    have he : ∀ v, fderiv ℝ (P ∘ X) v = P.comp (fderiv ℝ X v) :=
      fun v => (P.hasFDerivAt.comp v (hd v).hasFDerivAt).fderiv
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ => (1 : ℝ)) (g := P ∘ X) (v := EuclideanSpace.single k 1)
      (by simp) (by simp only [one_mul, he, ContinuousLinearMap.comp_apply]; exact iy k (mem_univ _))
      (by simpa using ip) (differentiable_const _) (P.differentiable.comp hd)
    simpa [he, Y, P] using h
  have he : velocityDivergence X = fun v => ∑ k, Y k v := by
    funext v
    exact sum_congr rfl fun k _ => divergence_coordinate hd v k
  rw [he, integral_finset_sum _ iy]
  exact ⟨integrable_finset_sum _ iy, sum_eq_zero fun k _ => hy k⟩

variable {f : Velocity → ℝ} {G H K a : ℝ}

theorem FluxWeight.pointwise_bound (hg : FluxWeight f K a) (hc : Continuous f) (v : Velocity) :
    ‖f v‖ * bracket v ^ 2 ≤ K * exp (-a * ‖v‖ ^ 2) := by
  let X (w : Velocity) := ‖f w‖ * bracket w ^ 2
  let Y (w : Velocity) := K * exp (-a * ‖w‖ ^ 2)
  have hX : Continuous X := by simp only [X, bracket_sq]; fun_prop
  have hY : Continuous Y := by unfold Y; fun_prop
  have he : (fun w => min (X w) (Y w)) =ᵐ[volume] X := hg.bound.mono fun _ hw =>
    min_eq_left hw
  exact min_eq_left_iff.mp (congrFun (Measure.eq_of_ae_eq he (hX.min hY) hX) v)

/-- Physical flux in the conservation form of the equation. -/
def landauMassFlux (f : Velocity → ℝ) (v : Velocity) := f v • meanFlux f v

def massFluxScale (G H K a : ℝ) :=
  K * (90 * H * K * fluxEnvelopeMass a + G * ((3 * G + 5 * H) * K * fluxEnvelopeMass a))

namespace FluxBounds

theorem massFlux_diff (h : FluxBounds f G H) (hg : FluxWeight f K a)
    (hd : Differentiable ℝ f) : Differentiable ℝ (landauMassFlux f) :=
  hd.smul (h.weightedFlux_diff hg)

theorem massFlux_derivative_bound (h : FluxBounds f G H) (hg : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v) (v : Velocity) :
    ‖fderiv ℝ (landauMassFlux f) v‖ ≤ massFluxScale G H K a * exp (-a * ‖v‖ ^ 2) := by
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  have hK := hg.nonneg
  have hm := fluxEnvelopeMass_nonneg hg.pos
  let B := (3 * G + 5 * H) * K * fluxEnvelopeMass a
  let D := 90 * H * K * fluxEnvelopeMass a
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hJ : ‖meanFlux f v‖ ≤ B := h.weighted_norm hg v
  have hdJ : ‖fderiv ℝ (meanFlux f) v‖ ≤ D * bracket v := by
    unfold D
    rw [mul_right_comm _ (fluxEnvelopeMass a)]
    exact h.weighted_derivative_norm hg v
  have hdf : ‖fderiv ℝ f v‖ ≤ ‖f v‖ * (G * bracket v) := by
    have he : ‖_root_.gradient f v‖ = ‖fderiv ℝ f v‖ :=
      (toDual ℝ Velocity).symm.norm_map _
    rw [← he, gradient_eq_density_smul_logGradient hd hp, norm_smul]
    exact mul_le_mul_of_nonneg_left (h.gradient v) (norm_nonneg _)
  have hsq : bracket v ≤ bracket v ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (bracket_pos v).le (bracket_ge_one v)
  have hf : ‖f v‖ * bracket v ≤ K * exp (-a * ‖v‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)).trans (hg.pointwise_bound hd.continuous v)
  have hdiff : Differentiable ℝ (meanFlux f) := h.weightedFlux_diff hg
  change ‖fderiv ℝ (f • meanFlux f) v‖ ≤ _
  rw [fderiv_smul (hd v) (hdiff v)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
  calc
    _ ≤ ‖f v‖ * (D * bracket v) + ‖f v‖ * (G * bracket v) * B :=
      add_le_add (mul_le_mul_of_nonneg_left hdJ (norm_nonneg _))
        (mul_le_mul hdf hJ (norm_nonneg _) (by have := bracket_pos v; positivity))
    _ = ‖f v‖ * bracket v * (D + G * B) := by ring
    _ ≤ K * exp (-a * ‖v‖ ^ 2) * (D + G * B) :=
      mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := by unfold D B massFluxScale; ring

theorem massFlux_integral (h : FluxBounds f G H) (hg : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v) :
    Integrable (velocityDivergence (landauMassFlux f)) ∧
      (∫ v, velocityDivergence (landauMassFlux f) v) = 0 := by
  have hi := gaussian_integrable_velocity hg.pos
  refine integral_velocityDivergence (h.massFlux_diff hg hd) ?_ ?_
  · let B := (3 * G + 5 * H) * K * fluxEnvelopeMass a
    have hB (v) : ‖meanFlux f v‖ ≤ B := h.weighted_norm hg v
    have hpB := (norm_nonneg _).trans (hB 0)
    refine (hi.const_mul (K * B)).mono' (h.massFlux_diff hg hd).continuous.aestronglyMeasurable ?_
    filter_upwards [hg.bound] with v hv
    rw [landauMassFlux, norm_smul, mul_right_comm K]
    exact mul_le_mul ((le_mul_of_one_le_right (norm_nonneg _)
      (by rw [bracket_sq]; simp)).trans hv) (hB v) (norm_nonneg _)
      (mul_nonneg hg.nonneg (exp_pos _).le)
  · refine (hi.const_mul (massFluxScale G H K a)).mono'
      (measurable_fderiv ℝ (landauMassFlux f)).norm.aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_norm]
    exact h.massFlux_derivative_bound hg hd hp v

end FluxBounds
end FengWangKac
