import FengWangKac.Defect

/-!
# Evolution of the tensor reference in Lemma 3.4

For a classical solution written in divergence form with flux f J,
the time derivative of the logarithm of the product is the sum of the
one-particle mean defects. This identifies the error in the master
equation for the product reference.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology

namespace FengWangKac

variable {N : ℕ} {f : Velocity → ℝ} {X : Velocity → Velocity} {v : Velocity}

theorem velocityDivergence_smul (hf : DifferentiableAt ℝ f v) (hX : DifferentiableAt ℝ X v) :
    velocityDivergence (fun w => f w • X w) v =
      f v * velocityDivergence X v + ⟪gradient f v, X v⟫_ℝ := by
  have hm (k : Fin 3) :
      gradient (fun w => f w * X w k) v =
        f v • gradient (fun w => X w k) v + X v k • gradient f v := by
    have hk : DifferentiableAt ℝ (fun w => X w k) v :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp v hX
    simp only [gradient, fderiv_fun_mul hf hk, map_add, map_smulₛₗ, starRingEnd_apply, star_trivial]
  simp only [velocityDivergence, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, mul_sum, ← sum_add_distrib, PiLp.smul_apply, smul_eq_mul, hm, PiLp.add_apply]
  rfl

theorem meanDefect_divergence (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hJ : DifferentiableAt ℝ (meanFlux f) v) :
    velocityDivergence (fun w => f w • meanFlux f w) v = f v * meanDefect f v := by
  rw [velocityDivergence_smul (hd v) hJ, gradient_eq_density_smul_logGradient hd hp,
    real_inner_smul_left, real_inner_comm, meanDefect, mul_add]

/-- The Landau equation at time t in the form ∂ₜf = ∇ · (f J). -/
def LandauFluxEquationAt (u : ℝ → Velocity → ℝ) (t : ℝ) : Prop :=
  ∀ v, HasDerivAt (fun r => u r v)
    (velocityDivergence (fun w => u t w • meanFlux (u t) w) v) t

variable {u : ℝ → Velocity → ℝ} {t : ℝ}

theorem LandauFluxEquationAt.log_derivative (he : LandauFluxEquationAt u t)
    (hd : Differentiable ℝ (u t)) (hp : ∀ v, 0 < u t v)
    (hJ : Differentiable ℝ (meanFlux (u t))) (v : Velocity) :
    HasDerivAt (fun r => log (u r v)) (meanDefect (u t) v) t := by
  have hh := (he v).log (hp v).ne'
  rwa [meanDefect_divergence hd hp (hJ v), mul_div_cancel_left₀ _ (hp v).ne'] at hh

theorem LandauFluxEquationAt.log_tensor (he : LandauFluxEquationAt u t)
    (ht : 0 < t) (hd : Differentiable ℝ (u t)) (hp : ∀ r, 0 ≤ r → ∀ v, 0 < u r v)
    (hJ : Differentiable ℝ (meanFlux (u t))) (V : Configuration N) :
    HasDerivAt (fun r => log (tensorDensity (u r) V)) (∑ i, meanDefect (u t) (V i)) t := by
  have hh : HasDerivAt (fun r => ∑ i, log (u r (V i))) (∑ i, meanDefect (u t) (V i)) t :=
    HasDerivAt.fun_sum (fun i _ => he.log_derivative hd (hp t ht.le) hJ (V i))
  apply hh.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with r hr
  exact log_prod _ _ (fun i _ => (hp r hr.le (V i)).ne')

/-- The mean-field defect equals the relative error in the reference
evolution. Only the tensor time derivative is used, with no smoothness
assumption on a particle density. -/
theorem LandauFluxEquationAt.defect_eq {G H : ℝ} (he : LandauFluxEquationAt u t)
    (ht : 0 < t) (hd : Differentiable ℝ (u t)) (hp : ∀ r, 0 ≤ r → ∀ v, 0 < u r v)
    (hJ : Differentiable ℝ (meanFlux (u t))) (hg : FluxBounds (u t) G H) :
    ∀ᵐ V : Configuration N ∂volume,
      meanFieldDefect (u t) V = (kacGenerator (tensorDensity (u t)) V / tensorDensity (u t) V -
        deriv (fun r => log (tensorDensity (u r) V)) t) / N := by
  filter_upwards [meanFieldDefect_eq_generator (N := N) hg hd (hp t ht.le)] with V hV
  rw [(he.log_tensor ht hd hp hJ V).deriv, hV]

end FengWangKac
