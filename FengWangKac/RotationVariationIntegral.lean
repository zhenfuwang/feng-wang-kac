import FengWangKac.RotationVariation
import FengWangKac.CompactMassTest
import FengWangKac.BernsteinProduct

/-!
# Integration of the linearized Fisher variation

A compact cutoff contributes a single derivative term. The remaining
quadratic form is the Dirichlet energy of the perturbation.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Rotation

open Bernstein

variable {f Y w : Velocity → ℝ}

def variationCost (w Y : Velocity → ℝ) (x : Velocity) : ℝ :=
  w x * ‖gradient Y x‖^2 + Y x * ⟪gradient w x,gradient Y x⟫_ℝ

theorem variationCost_integrable (hw : ContDiff ℝ ∞ w) (hk : HasCompactSupport w)
    (hf : Continuous f) (hY : ContDiff ℝ ∞ Y) :
    Integrable (fun x => f x * variationCost w Y x) := by
  have hc := (smooth_gradient hY).continuous
  have hg := (smooth_gradient hw).continuous
  have hs : HasCompactSupport (gradient w) := by
    exact (hk.fderiv ℝ).comp_left (g := (toDual ℝ Velocity).symm) (map_zero _)
  have h₁ : Integrable (fun x => w x * (f x * ‖gradient Y x‖^2)) :=
    (hw.continuous.mul (hf.mul (hc.norm.pow 2))).integrable_of_hasCompactSupport hk.mul_right
  have h₂ : Integrable (fun x => ⟪gradient w x,gradient Y x⟫_ℝ * (f x * Y x)) := by
    have hi : HasCompactSupport (fun x => ⟪gradient w x,gradient Y x⟫_ℝ) := by
      refine hs.mono fun x hx => ?_
      exact fun hz => hx (by simp [hz])
    exact ((hg.inner hc).mul (hf.mul hY.continuous)).integrable_of_hasCompactSupport hi.mul_right
  refine (h₁.add'' h₂).congr (ae_of_all _ fun x => ?_)
  unfold variationCost
  ring

theorem variation_ibp (hw : ContDiff ℝ ∞ w) (hk : HasCompactSupport w)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (hY : ContDiff ℝ ∞ Y) :
    (∫ x, w x * (f x * Y x * linearVariation (logDensity f) Y x)) =
      ∫ x, f x * variationCost w Y x := by
  let J := fun x => (w x * Y x) • (f x • gradient Y x)
  have hj : ContDiff ℝ 1 J :=
    ((hw.mul hY).smul (hf.smul (smooth_gradient hY))).of_le (by simp)
  have hc : HasCompactSupport J :=
    (show HasCompactSupport (fun x => w x * Y x) from hk.mul_right).smul_right
  obtain ⟨hi,hz⟩ := integral_velocityDivergence (hj.differentiable le_rfl)
    (hj.continuous.integrable_of_hasCompactSupport hc)
    ((hj.continuous_fderiv le_rfl).norm.integrable_of_hasCompactSupport (hc.fderiv ℝ).norm)
  rw [← sub_zero (∫ x, f x * variationCost w Y x),← hz,
    ← integral_sub (variationCost_integrable hw hk hf.continuous hY) hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hd := hf.differentiable (by simp)
  have hg := (smooth_gradient hY).differentiable (by simp)
  have hw' := hw.differentiable (by simp)
  have hy := hY.differentiable (by simp)
  dsimp only [J]
  have ha : DifferentiableAt ℝ (fun y => w y * Y y) x := (hw' x).mul (hy x)
  have hb : DifferentiableAt ℝ (fun y => f y • gradient Y y) x := (hd x).smul (hg x)
  rw [velocityDivergence_smul ha hb,
    velocityDivergence_smul (hd x) (hg x),velocity_gradient_mul (hw' x) (hy x),
    gradient_eq_density_smul_logGradient hd hp]
  simp only [linearVariation,variationCost,logGradient,inner_add_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

end FengWangKac.Rotation
