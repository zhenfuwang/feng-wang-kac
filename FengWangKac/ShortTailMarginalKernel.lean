import FengWangKac.ShortTailMoment
import FengWangKac.ShortFisherCoefficients

/-!
# The inverse-square moment of the two-particle reference law

Conditioning on the first velocity reduces this integral to the
uniform inverse-square convolution estimate for a Gaussian.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortTail

variable {L : ℝ}

theorem reference_inverse_square (hL : 0 < L) :
    Integrable (fun p : Velocity × Velocity =>
      ‖p.1-p.2‖⁻¹ ^ 2 * (reference L p.1 * reference L p.2)) := by
  let A := L * exp (2 * energyTilt L) / gaussianMomentBound L
  let α := 2 * energyTilt L
  have hA : 0 < A := div_pos (mul_pos hL (exp_pos _)) (moment_pos hL)
  have hα : 0 < α := mul_pos zero_lt_two (tilt_pos hL)
  have hc : Continuous (reference L) := by unfold reference; fun_prop
  have hn (x) := (reference_pos hL x).le
  have hw := MomentGrowth.weight_of_upper hc hn hA hα (fun _ => le_rfl)
  let K := A * exp (α/3) / (α/3)
  let B := 4*K * fluxEnvelopeMass (2 * (α/3))
  let J (p : Velocity × Velocity) := ‖p.1-p.2‖⁻¹ ^ 2 * (reference L p.1 * reference L p.2)
  have hj (x : Velocity) : Integrable (fun y => J (x,y)) ∧
      (∫ y, J (x,y)) ≤ B * reference L x := by
    obtain ⟨hi,hb⟩ := hw.inverse_square_integral hn x
    have he : (fun y => J (x,y)) =
        fun y => ((‖y-x‖ ^ 2)⁻¹ * reference L y) * reference L x := by
      ext y
      simp only [J,inv_pow,norm_sub_rev x y]
      ring
    rw [he]
    refine ⟨hi.mul_const _,?_⟩
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hb (hn x)
  have hm : Measurable J := by unfold J; fun_prop
  change Integrable J (volume.prod volume)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun x => (hj x).1,?_⟩
  apply ((reference_integrable hL).const_mul B).mono'
    hm.aestronglyMeasurable.norm.integral_prod_right'
  filter_upwards with x
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine le_trans (le_of_eq ?_) (hj x).2
  exact integral_congr_ae (ae_of_all _ fun y => Real.norm_of_nonneg
    (mul_nonneg (sq_nonneg _) (mul_nonneg (hn x) (hn y))))

end FengWangKac.ShortTail
