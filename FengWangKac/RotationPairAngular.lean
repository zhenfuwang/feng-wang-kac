import FengWangKac.RotationCommutation
import FengWangKac.FisherPairBasic
import FengWangKac.KacAngularGenerator
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Radial factors and the angular Laplacian

The relative velocity is half the particle separation. The Coulomb
coefficient at twice the relative velocity is therefore a sum of
angular projections multiplied by the inverse of twice its cubed norm.
Differentiating this radial factor adds no angular derivative.
-/

noncomputable section
open Finset Real InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Rotation.Pair

def numerator (g : Velocity → ℝ) (r : Velocity) :=
  ∑ i, X i g r • rot i r

theorem resolve (g : Velocity → ℝ) (r : Velocity) :
    ‖r‖ ^ 2 • gradient g r - ⟪r,gradient g r⟫_ℝ • r = numerator g r := by
  rw [KacAngular.resolve]
  refine sum_congr rfl fun i _ => ?_
  rw [← KacAngular.coordinate, Bernstein.gradient_inner]
  rfl

theorem twice (r p : Velocity) : coulomb ((2:ℝ) • r) p =
    (2 * ‖r‖ ^ 3)⁻¹ • (‖r‖ ^ 2 • p - ⟪r,p⟫_ℝ • r) := by
  by_cases hr : r = 0
  · simp [hr]
  have hn := norm_ne_zero_iff.mpr hr
  rw [coulomb,norm_smul,Real.norm_of_nonneg zero_le_two,real_inner_smul_left,
    smul_sub,smul_smul,smul_smul,smul_sub,smul_smul,smul_smul]
  congr 2 <;> field_simp

theorem projected (g : Velocity → ℝ) (r : Velocity) :
    coulomb ((2:ℝ) • r) (gradient g r) = (2 * ‖r‖ ^ 3)⁻¹ • numerator g r := by
  rw [twice,resolve]

theorem numerator_orthogonal (g : Velocity → ℝ) (r : Velocity) :
    ⟪r,numerator g r⟫_ℝ = 0 := by
  simp only [numerator,inner_sum,real_inner_smul_right,Commutation.perpendicular,
    mul_zero,sum_const_zero]

variable {g : Velocity → ℝ} {r : Velocity}

theorem numerator_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (numerator g) :=
  ContDiff.sum fun i _ => (X_smooth i hg).smul (rot_smooth i)

theorem div_rot (i : Fin 3) (r : Velocity) : velocityDivergence (rot i) r = 0 := by
  have hr : HasFDerivAt (rot i) (cross (axis i)).toContinuousLinearMap r :=
    (cross (axis i)).toContinuousLinearMap.hasFDerivAt
  rw [FisherPair.divergence_trace hr.differentiableAt,hr.fderiv]
  change (∑ j, rot i (axis j) j) = 0
  exact sum_eq_zero fun j _ => by linarith only [Commutation.skew i j j]

theorem div_numerator (hg : ContDiff ℝ ∞ g) (r : Velocity) :
    velocityDivergence (numerator g) r = lap g r := by
  let Y := fun i (r : Velocity) => X i g r • rot i r
  have hi (i : Fin 3) : DifferentiableAt ℝ (Y i) r :=
    ((X_smooth i hg).smul (rot_smooth i)).differentiable (by simp) r
  have he (i : Fin 3) : velocityDivergence (Y i) r = X i (X i g) r := by
    unfold Y
    rw [velocityDivergence_smul ((X_smooth i hg).differentiable (by simp) r)
      ((rot_smooth i).differentiable (by simp) r),div_rot,mul_zero,zero_add,
      Bernstein.gradient_inner]
    rfl
  rw [FisherPair.divergence_trace ((numerator_smooth hg).differentiable (by simp) r)]
  change FisherPair.trace (fderiv ℝ (fun x => ∑ i, Y i x) r) = _
  rw [fderiv_fun_sum (fun i _ => hi i),map_sum]
  exact sum_congr rfl fun i _ => (FisherPair.divergence_trace (hi i)).symm.trans (he i)

private theorem radial (hr : r ≠ 0) :
    DifferentiableAt ℝ (fun x : Velocity => (2 * ‖x‖ ^ 3)⁻¹) r ∧
      ∀ p : Velocity, ⟪r,p⟫_ℝ = 0 →
        ⟪gradient (fun x : Velocity => (2 * ‖x‖ ^ 3)⁻¹) r,p⟫_ℝ = 0 := by
  let a := fun t : ℝ => (2 * √t ^ 3)⁻¹
  have hn := norm_pos_iff.mpr hr
  have ha : DifferentiableAt ℝ a (‖r‖ ^ 2) := by
    unfold a
    exact (differentiableAt_const (2:ℝ) |>.mul
      ((differentiableAt_fun_id.sqrt (by positivity)).pow 3)).inv (show (2 : ℝ) * √(‖r‖ ^ 2) ^ 3 ≠ 0 by positivity)
  have hb := (hasFDerivAt_id (𝕜 := ℝ) r).norm_sq
  have hd := ha.hasFDerivAt.comp r hb
  have he : (fun x : Velocity => (2 * ‖x‖ ^ 3)⁻¹) = a ∘ (fun x : Velocity => ‖id x‖ ^ 2) := by
    funext x
    simp [a,Real.sqrt_sq (norm_nonneg _)]
  rw [he]
  refine ⟨hd.differentiableAt,fun p hp => ?_⟩
  rw [Bernstein.gradient_inner,Bernstein.D,hd.fderiv]
  simp [hp]

theorem angular_divergence (hg : ContDiff ℝ ∞ g) (hr : r ≠ 0) :
    velocityDivergence (fun x => coulomb ((2:ℝ) • x) (gradient g x)) r =
      lap g r / (2 * ‖r‖ ^ 3) := by
  simp_rw [projected]
  obtain ⟨ha,he⟩ := radial hr
  rw [velocityDivergence_smul ha ((numerator_smooth hg).differentiable (by simp) r),
    he _ (numerator_orthogonal g r),add_zero,div_numerator hg,div_eq_inv_mul]

end FengWangKac.Rotation.Pair
