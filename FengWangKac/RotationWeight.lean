import FengWangKac.RotationCoordinates
import FengWangKac.MomentGrowthCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smooth radial regularization of the Coulomb weight

The angular inequality uses the inverse fifth power. Multiplication
by the squared radius gives a regularization of the inverse cube
with bounded logarithmic radial slope, including at the origin.
-/

noncomputable section
open Real InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Rotation

open Solid

def core (s : ℝ) (r : Velocity) := (s + ‖r‖^2) ^ (-5/2 : ℝ)
def slope (s : ℝ) (r : Velocity) := 2 - 5 * ‖r‖^2 / (s + ‖r‖^2)
def shell (s : ℝ) (r : Velocity) := massCutoff s r ^ 2 * core s r
def kernel (s : ℝ) (r : Velocity) := ‖r‖^2 * shell s r

variable {s : ℝ}

theorem core_pos (hs : 0 < s) (r : Velocity) : 0 < core s r := by
  unfold core
  positivity

theorem core_smooth (hs : 0 < s) : ContDiff ℝ ∞ (core s) :=
  (contDiff_const.add rad_smooth).rpow_const_of_ne
    (fun r => (add_pos_of_pos_of_nonneg hs (sq_nonneg ‖r‖)).ne')

theorem slope_bound (hs : 0 < s) (r : Velocity) : |slope s r| ≤ 3 := by
  have h : 0 < s + ‖r‖^2 := by positivity
  have he : 5 * ‖r‖^2 / (s + ‖r‖^2) ≤ 5 := (div_le_iff₀ h).mpr (by linarith)
  unfold slope
  have hh : 0 ≤ 5 * ‖r‖^2 / (s + ‖r‖^2) := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem core_gradient (hs : 0 < s) (r : Velocity) :
    gradient (fun x => ‖x‖^2 * core s x) r = (slope s r * core s r) • r := by
  have hr : 0 < s + ‖r‖^2 := by positivity
  have h₁ := (hasStrictFDerivAt_norm_sq r).hasFDerivAt
  have h₂ := (h₁.const_add s).rpow_const (p := (-5/2:ℝ)) (Or.inl hr.ne')
  have he : (s + ‖r‖^2)^((-5/2:ℝ)-1) = core s r / (s + ‖r‖^2) := by
    rw [Real.rpow_sub hr, Real.rpow_one]
    rfl
  apply (toDual ℝ Velocity).injective
  rw [gradient,LinearIsometryEquiv.apply_symm_apply,map_smul]
  ext y
  have h₃ := h₁.mul h₂
  simp only [Pi.mul_def] at h₃
  unfold core
  rw [h₃.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,innerSL_apply,toDual_apply,two_smul]
  unfold core at he
  rw [he,slope]
  field_simp
  ring

end FengWangKac.Rotation
