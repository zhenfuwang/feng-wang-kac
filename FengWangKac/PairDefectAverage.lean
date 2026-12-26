import FengWangKac.PairDefectTangent
import FengWangKac.FluxRewriteMean

/-!
# Averaging the pair interaction at each fixed velocity

The divergence in the first velocity gives the divergence of the mean
flux. For the other divergence, the differentiated variable ranges
over all of velocity space. Tangency at the forbidden collision point
gives zero integral with the partner held fixed.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {G H K a : ℝ}

theorem FluxBounds.partner_tangent (h : FluxBounds f G H) (hw : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hp : ∀ x, 0 < f x) (v : Velocity) :
    PairDefect.Tangent v (fun w => f w • collisionFlux f w v) := by
  refine ⟨fun w he => (hd w).smul (h.differentiableAt_flux he.symm),?_,?_,?_⟩
  · refine (h.weighted_integrable hw v).neg.congr (ae_of_all _ fun w => ?_)
    simp only [Pi.neg_apply,collisionFlux_swap f v w,smul_neg]
  · let C := (3 * G + 5 * H) * bracket v ^ 2
    have hC : 0 ≤ C := (norm_nonneg _).trans (h.flux_right 0 v)
    refine (((fluxEnvelope_integrable hw.pos v).const_mul (90 * H * K * bracket v)).add
      ((gaussian_integrable_velocity hw.pos).const_mul (K * G * C))).mono'
      (measurable_fderiv ℝ _).norm.aestronglyMeasurable ?_
    filter_upwards [ae_velocity_ne v,hw.bound,h.weighted_derivative_majorant hw v]
      with w he hb hmaj
    rw [Real.norm_of_nonneg (norm_nonneg _),fderiv_fun_smul (hd w)
      (h.differentiableAt_flux he.symm)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul_of_nonneg_left (h.flux_derivative_le he.symm)
        (norm_nonneg _)).trans ?_
      rw [norm_sub_rev,add_comm (bracket w ^ 2)]
      exact hmaj he
    · have heq : ‖_root_.gradient f w‖ = ‖fderiv ℝ f w‖ := (toDual ℝ Velocity).symm.norm_map _
      have hg : ‖fderiv ℝ f w‖ ≤ ‖f w‖ * (G * bracket w) := by
        rw [← heq,gradient_eq_density_smul_logGradient hd hp,norm_smul]
        exact mul_le_mul_of_nonneg_left (h.gradient w) (norm_nonneg _)
      have hf : ‖f w‖ * bracket w ≤ K * exp (-a * ‖w‖ ^ 2) := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hb
        rw [sq]
        exact le_mul_of_one_le_right (bracket_pos w).le (bracket_ge_one w)
      calc
        _ ≤ ‖f w‖ * (G * bracket w) * C :=
          mul_le_mul hg (h.flux_right w v) (norm_nonneg _) ((norm_nonneg _).trans hg)
        _ = ‖f w‖ * bracket w * (G*C) := by ring
        _ ≤ K * exp (-a * ‖w‖ ^ 2) * (G*C) :=
          mul_le_mul_of_nonneg_right hf (mul_nonneg h.gradient_nonneg hC)
        _ = _ := by ring
  · intro w
    rw [real_inner_smul_right,collisionFlux_orthogonal,mul_zero]

namespace PairDefect

def directed (f : Velocity → ℝ) (T : Velocity → Velocity → Velocity) (v w : Velocity) :=
  velocityDivergence (fun x => T x w) v + ⟪T v w, logGradient f v⟫_ℝ

theorem partner_zero {T : Velocity → Velocity → Velocity} {v : Velocity}
    (hd : Differentiable ℝ f) (hp : ∀ x, 0 < f x)
    (hT : ∀ w, v ≠ w → DifferentiableAt ℝ (fun x => T x v) w)
    (ht : Tangent v (fun w => f w • T w v)) :
    Integrable (fun w => directed f T w v * f w) ∧
    (∫ w, directed f T w v * f w) = 0 := by
  have he : (fun w => directed f T w v * f w) =ᵐ[volume]
      velocityDivergence (fun w => f w • T w v) := by
    filter_upwards [ae_velocity_ne v] with w hw
    rw [directed,velocityDivergence_smul (hd w) (hT w hw),
      gradient_eq_density_smul_logGradient hd hp,real_inner_smul_left,real_inner_comm]
    ring
  exact ⟨ht.divergence_integrable.congr he.symm, (integral_congr_ae he).trans ht.divergence_zero⟩

end PairDefect

theorem FluxBounds.directedDefect_zero (h : FluxBounds f G H) (hw : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hp : ∀ x, 0 < f x) (v : Velocity) :
    Integrable (fun w => directedDefect f w v * f w) ∧
    (∫ w, directedDefect f w v * f w) = 0 :=
  PairDefect.partner_zero (T := collisionFlux f) hd hp (fun _ he =>
    h.differentiableAt_flux he.symm) (h.partner_tangent hw hd hp v)

/-- Lemma 3.4 and Definition 4.1. The equality holds for every v. -/
theorem FluxBounds.pairDefect_mean (h : FluxBounds f G H) (hw : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hp : ∀ x, 0 < f x) (v : Velocity) :
    Integrable (fun w => pairDefect f v w * f w) ∧
    (∫ w, pairDefect f v w * f w) = meanDefect f v := by
  obtain ⟨hi,he⟩ := FisherPair.mean h hw v
  obtain ⟨hj,hz⟩ := h.directedDefect_zero hw hd hp v
  simp only [pairDefect,add_mul]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,he,hz,add_zero]

end FengWangKac
