import FengWangKac.RotationVariation

/-!
# Coordinate formulas for first variations

We write the scalar variation as a sum over fixed Cartesian directions.
The resulting chain rule applies both to a single velocity and to a
slice of a smooth function of two velocities.
-/

noncomputable section
open Real Finset InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Rotation
open Bernstein

namespace Commutation

theorem component (f : Velocity → ℝ) (x : Velocity) (j : Fin 3) :
    gradient f x j = D (axis j) f x := by
  rw [← gradient_inner]
  simp only [axis,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul]

theorem divergence (f : Velocity → ℝ) (x : Velocity) :
    velocityDivergence (gradient f) x = ∑ j, D (axis j) (D (axis j) f) x := by
  unfold velocityDivergence
  refine sum_congr rfl fun j _ => ?_
  rw [component,show (fun y => gradient f y j) = D (axis j) f from funext fun y => component f y j]

theorem variation_eq (h : Velocity → ℝ) (x : Velocity) :
    variation h x = ∑ j, (-D (axis j) (D (axis j) h) x - (D (axis j) h x) ^ 2 / 2) := by
  rw [variation,divergence,EuclideanSpace.norm_sq_eq,sum_sub_distrib,sum_neg_distrib,
    ← sum_div]
  simp only [Real.norm_eq_abs,sq_abs,component]

theorem linear_eq (h Y : Velocity → ℝ) (x : Velocity) :
    linearVariation h Y x =
      ∑ j, (-D (axis j) (D (axis j) Y) x - D (axis j) h x * D (axis j) Y x) := by
  rw [linearVariation,divergence,sum_sub_distrib,sum_neg_distrib,
    real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  have he : (gradient h x).ofLp ⬝ᵥ (gradient Y x).ofLp =
      ∑ j, D (axis j) h x * D (axis j) Y x := by
    simp only [← component]
    rfl
  rw [he]

private theorem cell {a b : Velocity → ℝ} {x : Velocity}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (p : Velocity) :
    D p (fun y => -b y - a y ^ 2 / 2) x = -D p b x - a x * D p a x := by
  have hd := hb.hasFDerivAt.neg.sub ((ha.hasFDerivAt.mul ha.hasFDerivAt).mul_const ((2:ℝ)⁻¹))
  simp only [Pi.mul_def,Pi.neg_def,Pi.sub_def] at hd
  simp only [sq,div_eq_mul_inv,D,hd.fderiv,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    smul_eq_mul]
  ring

theorem derivative {a b : Fin 3 → Velocity → ℝ} {x : Velocity}
    (ha : ∀ j, DifferentiableAt ℝ (a j) x) (hb : ∀ j, DifferentiableAt ℝ (b j) x)
    (p : Velocity) :
    D p (fun y => ∑ j, (-b j y - (a j y)^2 / 2)) x =
      ∑ j, (-D p (b j) x - a j x * D p (a j) x) := by
  have hc (j : Fin 3) : DifferentiableAt ℝ (fun y => -b j y - (a j y)^2 / 2) x :=
    by
      simp only [div_eq_mul_inv]
      exact (hb j).neg.sub (((ha j).pow 2).mul_const _)
  rw [D_sum hc]
  exact sum_congr rfl fun j _ => cell (ha j) (hb j) p

end Commutation

theorem variation_smooth {h : Velocity → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (variation h) := by
  rw [show variation h = _ from funext (Commutation.variation_eq h)]
  exact ContDiff.sum fun j _ => (smooth_D (smooth_D hh (axis j)) _).neg.sub
    (((smooth_D hh _).pow 2).div_const _)

theorem linearVariation_smooth {h Y : Velocity → ℝ}
    (hh : ContDiff ℝ ∞ h) (hy : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (linearVariation h Y) := by
  rw [show linearVariation h Y = _ from funext (Commutation.linear_eq h Y)]
  exact ContDiff.sum fun j _ => (smooth_D (smooth_D hy (axis j)) _).neg.sub
    ((smooth_D hh _).mul (smooth_D hy _))

end FengWangKac.Rotation
