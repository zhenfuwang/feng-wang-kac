import FengWangKac.RotationEnergy
import FengWangKac.RotationVariationIntegral
import FengWangKac.RotationShell

/-!
# Cutoff errors in the center and relative Dirichlet forms

The factor multiplying the error is independent of the regularization.
Both errors are measured against the uncut inverse cube.
-/

noncomputable section
open Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Rotation

variable {s L : ℝ}

def mask (s : ℝ) (x : Velocity) := massCutoff s x ^ 2

theorem mask_weight (hs : 0 < s) : Weight (mask s) := by
  have hχ := MomentGrowth.cutoff_smooth s
  have hw : Weight (massCutoff s) := by
    refine ⟨hχ,massCutoff_compact hs,fun _ => fluxCutoff_nonneg _ _,?_,cutoff_tangent s⟩
    intro x
    simp [massCutoff,fluxCutoff,bracket]
  unfold mask
  simp only [sq]
  exact hw.mul hχ hw.nonneg hw.even hw.tangent

theorem mask_le (s : ℝ) (x : Velocity) : mask s x ≤ 1 :=
  pow_le_one₀ (fluxCutoff_nonneg _ _) (fluxCutoff_le_one _ _)

theorem mask_gradient (s : ℝ) (x : Velocity) :
    gradient (mask s) x = (2 * massCutoff s x) • gradient (massCutoff s) x := by
  have hd := (MomentGrowth.cutoff_smooth s).differentiable (by simp) x
  unfold mask
  simp only [sq]
  rw [velocity_gradient_mul hd hd,two_mul,add_smul]

theorem center_cost (s : ℝ) (Y : Velocity → ℝ) (x : Velocity)
    (hL : ‖gradient (massCutoff s) x‖ ≤ L) :
    -(40 * L^2 * Y x^2) ≤ variationCost (mask s) Y x := by
  rw [variationCost,mask_gradient,real_inner_smul_left,mask]
  have h := cutoff_square (massCutoff s x) (Y x) (gradient (massCutoff s) x) (gradient Y x)
  linarith only [h,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hL 2)
    (sq_nonneg (Y x)),mul_nonneg (sq_nonneg (massCutoff s x)) (sq_nonneg ‖gradient Y x‖)]

theorem relative_cost (hs : 0 < s) (Y : Velocity → ℝ) (x : Velocity)
    (hL : ‖gradient (massCutoff s) x‖ ≤ L) :
    39/40 * shell s x * (angularEnergy Y x - 12/5 * Y x^2) -
      40 * L^2 * (‖x‖^2 * core s x * Y x^2) ≤ variationCost (kernel s) Y x := by
  have hc := core_pos hs x
  have hχ := (mask_weight hs).smooth.differentiable (by simp) x
  have h₀ : DifferentiableAt ℝ (fun r : Velocity => ‖r‖^2 * core s r) x :=
    (Solid.rad_smooth.mul (core_smooth hs)).differentiable (by simp) x
  have he : kernel s = fun r => mask s r * (‖r‖^2 * core s r) := by
    ext r
    unfold kernel mask shell
    ring
  rw [variationCost,he,velocity_gradient_mul hχ h₀,mask_gradient,core_gradient hs,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,mask,shell]
  simp only [mask]
  have h₁ := mul_le_mul_of_nonneg_left (radial_square (slope_bound hs x) Y x)
    (show 0 ≤ (massCutoff s x)^2 * core s x by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (cutoff_square (massCutoff s x) (Y x)
    (gradient (massCutoff s) x) (gradient Y x)) (show 0 ≤ ‖x‖^2 * core s x by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hL 2)
    (show 0 ≤ ‖x‖^2 * core s x * Y x^2 by positivity)
  linarith only [h₁,h₂,h₃]

end FengWangKac.Rotation
