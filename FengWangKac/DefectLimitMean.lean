import FengWangKac.DefectLimitPoint
import FengWangKac.MovingLog

/-! # Passing a limit through the partner average of the directed defect -/

noncomputable section
open MeasureTheory Real Filter
open scoped Topology InnerProductSpace

namespace FengWangKac.DefectLimit

variable {f : Velocity → ℝ} {g : ℕ → Velocity → ℝ}
  {G H G' H' A a B b : ℝ}

theorem partner_bound (h : FluxBounds f G H) (hw : FluxWeight f A a) (v : Velocity) :
    ∀ᵐ w ∂volume, ‖directedDefect f v w * f w‖ ≤
      3 * (90 * H * A * bracket v) * fluxEnvelope a v w +
      (3 * G + 5 * H) * A * (G * bracket v) * exp (-a * ‖w‖ ^ 2) := by
  filter_upwards [ae_velocity_ne v,h.weighted_derivative_majorant hw v,h.weighted_flux_le hw v]
    with w hne hd hf
  have hd' := (velocityDivergence_le (h.differentiableAt_flux hne)).trans
    (mul_le_mul_of_nonneg_left (h.flux_derivative_le hne) (by norm_num))
  rw [directedDefect,norm_mul,mul_comm,Real.norm_eq_abs (velocityDivergence _ _ + _)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (norm_nonneg _)).trans ?_
  rw [mul_add]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left hd' (norm_nonneg _)).trans (by
      linarith only [hd hne])
  rw [norm_smul] at hf
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul hf (h.gradient v) (norm_nonneg _) ((by positivity :
      0 ≤ ‖f w‖ * ‖collisionFlux f v w‖).trans hf)).trans_eq (by ring)

theorem mean (hf : FluxBounds f G H) (hw : FluxWeight f A a)
    (hg : ∀ n, FluxBounds (g n) G' H') (hg' : ∀ n, FluxWeight (g n) B b)
    (h₀ : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (h₁ : ∀ x, Tendsto (fun n => logGradient (g n) x) atTop (𝓝 (logGradient f x)))
    (h₂ : ∀ x, Tendsto (fun n => logHessian (g n) x) atTop (𝓝 (logHessian f x)))
    (v : Velocity) :
    Tendsto (fun n => meanDefect (g n) v) atTop (𝓝 (meanDefect f v)) := by
  have hb := (hg' 0).pos
  have hi := (fluxEnvelope_integrable hb v).const_mul (3 * (90 * H' * B * bracket v))
  have hj := (gaussian_integrable_velocity hb).const_mul ((3 * G' + 5 * H') * B * (G' * bracket v))
  have he (n) := (FisherPair.mean (hg n) (hg' n) v).2
  simp_rw [← (FisherPair.mean hf hw v).2, ← he]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (FisherPair.mean (hg n) (hg' n) v).1.aestronglyMeasurable)
    (hi.add hj) (fun n => partner_bound (hg n) (hg' n) v) ?_
  filter_upwards [ae_velocity_ne v] with w hne
  exact (directed hf hg h₁ h₂ hne).mul (h₀ w)

end FengWangKac.DefectLimit
