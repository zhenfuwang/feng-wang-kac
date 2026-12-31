import FengWangKac.BoltzmannCurvatureUniversal
import FengWangKac.BoltzmannFisherIntegratedGap

/-! # Angular mismatch controlled by a first-derivative cost -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v w x y z : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


def field (g : Velocity → ℝ) (e : Direction) :=
  exp (g e) * ‖gradient g e‖^2 / 2

theorem field_nonneg (g : Velocity → ℝ) (e : Direction) : 0 ≤ field g e := by
  unfold field
  positivity

theorem field_cont (hg : ContDiff ℝ 2 g) : Continuous (field g) := by
  have h := Curvature.gradient_cont hg
  have h' := hg.continuous
  unfold field
  fun_prop

theorem energy_field (g : Velocity → ℝ) (e d : Direction) :
    2 * Curvature.energy g e d ≤ field g e := by
  have hi := abs_real_inner_le_norm (gradient g e) (d:Velocity)
  rw [unit_norm,mul_one] at hi
  have hh := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hh
  rw [Curvature.energy,Curvature.speed,mul_pow,Curvature.root_sq,div_pow,field]
  linarith only [mul_le_mul_of_nonneg_left hh (exp_pos (g e)).le]

theorem field_frame_int (hg : ContDiff ℝ 2 g) :
    Integrable (fun U => field g (rotate U pole)) uniformFrame := by
  have h := (field_cont hg).comp (continuous_fst (Y := Direction))
  exact Curvature.rotated_int h (pole,equator)

/-- The translation estimate on a great circle retains the sine square,
so its angular integral only costs the second moment of the kernel. -/
theorem mean_contrast (hg : ContDiff ℝ 2 g) (he : ∀ v, g (-v) = g v) (e d : Direction) :
    (∫ U, contrast g (Curvature.rotated (e,d) U) ∂uniformFrame) ≤
      (1 - dot e d ^ 2) * ∫ U, field g (rotate U pole) ∂uniformFrame := by
  have hi := integral_mono (Curvature.rotated_int (Curvature.contrast_cont hg) (e,d))
    ((Curvature.jump_int hg e d).const_mul 2)
    (fun U => Curvature.contrast_bound g (rotate U e) (rotate U d))
  rw [integral_const_mul] at hi
  have hh := Curvature.difference hg he (arccos (dot e d))
  rw [Curvature.same_angle] at hh
  have hd : sin (arccos (dot e d)) ^ 2 = 1 - dot e d ^ 2 := by
    have hc := Real.sin_sq_add_cos_sq (arccos (dot e d))
    rw [Real.cos_arccos (abs_le.mp (abs_dot e d)).1 (abs_le.mp (abs_dot e d)).2] at hc
    linarith
  have hm (z : Direction) : Continuous (fun U => frameMap U z) :=
    frame_apply_continuous.comp (continuous_id.prodMk continuous_const)
  have hk : Integrable (fun U => Curvature.energy g (frameMap U pole) (frameMap U equator))
      uniformFrame :=
    ((Curvature.energy_cont hg).comp ((hm pole).prodMk (hm equator))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv := integral_mono (hk.const_mul 2) (field_frame_int hg)
    (fun U => energy_field g (rotate U pole) (rotate U equator))
  rw [integral_const_mul] at hv
  rw [← hd]
  refine hi.trans ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

theorem second_average (b : Angular) (e : Direction) :
    (∫⁻ d, ENNReal.ofReal (secondWeight b (dot e d)) ∂surface) = ENNReal.ofReal b.betaTwo := by
  rw [← ofReal_integral_eq_lintegral_ofReal (b.second_integrable e)
    (ae_of_all _ (b.second_nonneg e)),b.second_integral]

theorem angular_contrast (b : Angular) (hg : ContDiff ℝ 2 g) (he : ∀ v, g (-v) = g v) :
    circle b (contrast g) ≤ ENNReal.ofReal b.betaTwo *
      ∫⁻ e, ENNReal.ofReal (field g e) ∂surface := by
  let m := ∫ U, field g (rotate U pole) ∂uniformFrame
  have hc (z) : 0 ≤ contrast g z := by unfold contrast mismatch; positivity
  have hm : Measurable (fun e => ENNReal.ofReal (field g e)) :=
    (field_cont hg).measurable.ennreal_ofReal
  rw [Curvature.orbit_formula b (Curvature.contrast_cont hg) hc,surface_frame hm pole,
    ← ofReal_integral_eq_lintegral_ofReal (field_frame_int hg)
      (ae_of_all _ fun _ => field_nonneg g _)]
  trans ∫⁻ _ : Direction, ENNReal.ofReal b.betaTwo * ENNReal.ofReal m ∂surface
  · refine lintegral_mono fun e => ?_
    rw [← second_average b e,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun d =>
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (mean_contrast hg he e d))
        (by positivity)).trans_eq ?_
    have hd := pow_le_pow_left₀ (abs_nonneg _) (abs_dot e d) 2
    rw [sq_abs,one_pow] at hd
    rw [secondWeight,ENNReal.ofReal_mul (sub_nonneg.mpr hd),
      ENNReal.ofReal_mul (sub_nonneg.mpr hd)]
    exact by unfold m; ac_rfl
  rw [lintegral_const]
  exact le_of_eq (by unfold m; ac_rfl)

end Fisher.Weighted
end FengWangKac.Boltzmann
