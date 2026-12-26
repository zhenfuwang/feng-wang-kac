import FengWangKac.MovingLogSmooth

/-!
# The logarithmic test for the moving weak equation

The logarithmic time derivative equals a sum of mean defects. Uniform
bounds on the one-particle logarithmic derivatives and on the Gaussian
profile control this sum on every fixed energy branch, all the way down
to positive times arbitrarily close to zero.
-/

noncomputable section
open Set Real MeasureTheory
open scoped ContDiff InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ} {u : ℝ → Velocity → ℝ}
  {f : Velocity → ℝ} {K l L G H A a : ℝ}

def meanDefectScale (G H A a : ℝ) :=
  |3 * (90 * H * A * fluxEnvelopeMass a) + ((3 * G + 5 * H) * A * fluxEnvelopeMass a) * G|

theorem FluxBounds.meanDefect_bound (h : FluxBounds f G H) (hg : FluxWeight f A a)
    (v : Velocity) :
    |meanDefect f v| ≤ meanDefectScale G H A a * bracket v ^ 2 := by
  have hd := (velocityDivergence_le (h.weightedFlux_diff hg v)).trans
    (mul_le_mul_of_nonneg_left (h.weighted_derivative_norm hg v) (by norm_num : (0 : ℝ) ≤ 3))
  have hi := (abs_real_inner_le_norm (meanFlux f v) (logGradient f v)).trans
    (mul_le_mul (h.weighted_norm hg v) (h.gradient v) (norm_nonneg _)
      ((norm_nonneg _).trans (h.weighted_norm hg v)))
  unfold meanDefect meanDefectScale
  refine (abs_add_le _ _).trans ((add_le_add hd hi).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (bracket_ge_one v) (by decide : 2 ≠ (0 : ℕ))) (abs_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) (bracket_pos v).le)
  exact le_of_eq (by ring)

/-- Pointwise control by the total energy, with no time-dependent constant. -/
theorem logTensor_rate_bound (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hl : 0 < l) (hL : 0 < L) (hf : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hb : ∀ t, 0 < t → FluxBounds (u t) G H) (he : ∀ t, 0 < t → LandauFluxEquationAt u t)
    (t : ℝ) (ht : 0 < t) (V : Configuration N) :
    |testTimeDerivative (fun r => logTensor (u r)) t V| ≤
      meanDefectScale G H (L * exp (l / 3) / (l / 3)) (2 * (l / 3)) * energy V := by
  have hg := (hf t ht.le).fluxWeight hl hL
  have hd := (smooth_density_slice hu ht).differentiable (by simp)
  have hJ : Differentiable ℝ (meanFlux (u t)) := (hb t ht).weightedFlux_diff hg
  have hp (r : ℝ) (hr : 0 ≤ r) := (hf r hr).pos
  have heq : testTimeDerivative (fun r => logTensor (u r)) t V = ∑ i, meanDefect (u t) (V i) :=
    ((he t ht).log_tensor ht hd hp hJ V).deriv
  rw [heq, energy, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => (hb t ht).meanDefect_bound hg (V i))

/-- The generator bound is the only particle-law input to this construction. -/
theorem movingTestData_logTensor (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (h₀ : Continuous (u 0)) (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hl : 0 < l) (hL : 0 < L) (hf : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hb : ∀ t, 0 < t → FluxBounds (u t) G H) (he : ∀ t, 0 < t → LandauFluxEquationAt u t)
    (hg : ∀ T, 0 < T → ∃ b : ℝ → ℝ, IntervalIntegrable b volume 0 T ∧
      ∀ᵐ s ∂volume.restrict (Ioc 0 T),
        ContinuousOn (frozenGeneratorRate F (fun r => logTensor (u r)) s) (Ioc 0 T) ∧
        (∀ r ∈ Ioc 0 T, |frozenGeneratorRate F (fun q => logTensor (u q)) s r| ≤ b s) ∧
        Integrable (fun V => kacGenerator (logTensor (u s)) V * F s V)) :
    MovingTestData F (fun r => logTensor (u r)) K := by
  have hp (r : ℝ) (hr : 0 ≤ r) := (hf r hr).pos
  refine ⟨fun t ht => smooth_logTensor hu hp ht, fun t ht => smooth_logTensor_rate hu hp ht,
    ?_, continuousOn_logTensor ht hp, ?_, continuousOn_logTensor_rate hu hp, ?_, hg⟩
  · have hc : Continuous (tensorDensity (N := N) (u 0)) :=
      continuous_finset_prod _ fun i _ => h₀.comp (continuous_apply i)
    exact hc.log fun V => (tensorDensity_pos (hp 0 le_rfl) V).ne'
  · intro V t ht'
    have hd := (smooth_density_slice hu ht').differentiable (by simp)
    have hJ : Differentiable ℝ (meanFlux (u t)) :=
      (hb t ht').weightedFlux_diff ((hf t ht'.le).fluxWeight hl hL)
    exact ((he t ht').log_tensor ht' hd hp hJ V).differentiableAt
  · intro T _
    let D := meanDefectScale G H (L * exp (l / 3) / (l / 3)) (2 * (l / 3))
    have hD : 0 ≤ D := abs_nonneg _
    refine ⟨D * |K * N|, by positivity, ?_⟩
    intro t ht' V hV
    exact (logTensor_rate_bound hu hl hL hf hb he t ht'.1 V).trans
      (mul_le_mul_of_nonneg_left ((show energy V ≤ K * N from hV).trans (le_abs_self _)) hD)

end FengWangKac
