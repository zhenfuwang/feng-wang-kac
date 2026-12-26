import FengWangKac.BarrierLandau
import FengWangKac.ScoreTrace
import FengWangKac.SpatialProfile

/-!
# Positivity and the initial gradient for the absolute gradient estimate

Before deriving pointwise decay one only has a bounded diffusion
coefficient. This suffices for a positive Gaussian minorant on every
finite time interval. The logarithmic Hessian trace then recovers
continuity of the ordinary gradient through time zero.
-/

noncomputable section
open Real Set

namespace FengWangKac

variable {a : InitialBounds} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
  {σ : ℝ → Velocity → DiffusionFrame} {C K : ℝ}

/-- Differentiability at time zero follows by exponentiating the logarithm. -/
theorem InitialDensity.differentiable (hi : InitialDensity a f) : Differentiable ℝ f := by
  simpa only [logDensity, exp_log (hi.pos _)] using hi.log_diff.exp

/-- The upper bound on f converts the initial score bound into an
absolute gradient estimate. -/
theorem InitialDensity.absolute_gradient_bound (hi : InitialDensity a f)
    (hu : ∀ v, f v ≤ K) (v : Velocity) :
    ‖gradient f v‖ ≤ K * a.L₁ * bracket v := by
  rw [gradient_eq_density_smul_logGradient hi.differentiable hi.pos, norm_smul,
    Real.norm_of_nonneg (hi.nonneg v), mul_assoc]
  exact mul_le_mul (hu v) (hi.gradient_bound v) (norm_nonneg _) ((hi.nonneg v).trans (hu v))

/-- A trace bound suffices for the decaying Gaussian subsolution. -/
theorem IsClassicalLandauSolution.finite_lower_of_bounded_coefficients
    (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0)) (hC : 0 < C)
    (hu : ∀ t, 0 < t → ∀ v p, landauQuadratic (u t) v p ≤ C * ‖p‖ ^ 2) :
    ∀ t, 0 ≤ t → ∀ v, gaussianBarrier
      (exp (-log maxwellianScale - 3 / 2 - 8 * a.L₁)) (2 * a.L₁)
      (2 * (2 * a.L₁) * (3 * C) + 1) t v ≤ u t v := by
  have hb := mul_pos zero_lt_two a.gradient_pos
  refine gaussianBarrier_comparison σ (exp_pos _) hb (by positivity) h.continuous h.space
    h.time h.nonneg hi.gaussian_lower h.supersolution ?_
  intro t ht v _
  have htr : frameTrace (σ t v) ≤ 3 * C := by
    rw [frameTrace_eq_sum_basis]
    calc
      _ ≤ ∑ _ : Fin 3, C := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [h.factor t ht]
        simpa only [EuclideanSpace.norm_single, norm_one, one_pow, mul_one] using
          hu t ht v (EuclideanSpace.single i 1)
      _ = _ := by simp
  have hq : 0 ≤ frameQuadratic (σ t v) v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left htr (mul_pos zero_lt_two hb).le,
    mul_nonneg (by positivity : 0 ≤ 4 * (2 * a.L₁) ^ 2) hq]

theorem IsClassicalLandauSolution.positive_of_bounded_coefficients
    (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0)) (hC : 0 < C)
    (hu : ∀ t, 0 < t → ∀ v p, landauQuadratic (u t) v p ≤ C * ‖p‖ ^ 2) :
    ∀ t, 0 ≤ t → ∀ v, 0 < u t v :=
  fun t ht v => (gaussianBarrier_pos (exp_pos _) _ _ _ _).trans_le
    (h.finite_lower_of_bounded_coefficients hi hC hu t ht v)

/-- Joint continuity of the ordinary gradient follows from that of the
density and logarithmic Hessian, even on the initial slice. -/
theorem continuousOn_absolute_gradient (h : IsClassicalLandauSolution u σ)
    (hi : InitialDensity a (u 0)) (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v)
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  have hd (t : ℝ) (ht : 0 ≤ t) : Differentiable ℝ (u t) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hi.differentiable
    · exact (h.space t ht).differentiable (by simp)
  have hl (t : ℝ) (ht : 0 ≤ t) : Differentiable ℝ (logDensity (u t)) :=
    (hd t ht).log fun v => (hp t ht v).ne'
  have hg (t : ℝ) (ht : 0 ≤ t) : Differentiable ℝ (logGradient (u t)) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hi.gradient_diff
    · exact (contDiff_logGradient (hp t ht.le) (h.space t ht)).differentiable le_rfl
  have hs := continuousOn_logGradient_of_continuous_hessian hp h.continuous hl hg hh
  exact (h.continuous.smul hs).congr fun z hz =>
    gradient_eq_density_smul_logGradient (hd z.1 hz.1) (hp z.1 hz.1) z.2

end FengWangKac
