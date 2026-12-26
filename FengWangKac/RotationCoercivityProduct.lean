import FengWangKac.RotationCoercivity
import FengWangKac.Initial
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Angular derivatives in center and relative coordinates

At fixed center c the product u(c+r) u(c-r) is even in r. The first
rotation differentiates its logarithm by the difference of the scores.
The second rotation differentiates both that difference and the moving
rotation field, giving a sum of two terms in the stated order.
-/

noncomputable section
open Real InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Rotation

def centeredProduct (u : Velocity → ℝ) (c r : Velocity) := u (c+r) * u (c-r)

variable {u : Velocity → ℝ}

theorem centeredProduct_even (u : Velocity → ℝ) (c r : Velocity) :
    centeredProduct u c (-r) = centeredProduct u c r := by
  simp only [centeredProduct,← sub_eq_add_neg,sub_neg_eq_add,mul_comm]

theorem centeredProduct_pos (hp : ∀ x, 0 < u x) (c r : Velocity) :
    0 < centeredProduct u c r := mul_pos (hp _) (hp _)

theorem centeredProduct_smooth (hu : ContDiff ℝ ∞ u) (c : Velocity) :
    ContDiff ℝ ∞ (centeredProduct u c) :=
  (hu.comp (contDiff_const.add contDiff_id)).mul (hu.comp (contDiff_const.sub contDiff_id))

private theorem along_plus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Velocity → E} (hf : Differentiable ℝ f) (c r : Velocity) :
    HasFDerivAt (fun x => f (c+x)) (fderiv ℝ f (c+r)) r := by
  have ha : HasFDerivAt (fun x : Velocity => c+x) (ContinuousLinearMap.id ℝ Velocity) r :=
    (hasFDerivAt_id r).const_add c
  exact ((hf (c+r)).hasFDerivAt.comp r ha)

private theorem along_minus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Velocity → E} (hf : Differentiable ℝ f) (c r : Velocity) :
    HasFDerivAt (fun x => f (c-x)) (-fderiv ℝ f (c-r)) r := by
  have ha : HasFDerivAt (fun x : Velocity => c-x) (-(ContinuousLinearMap.id ℝ Velocity)) r :=
    (hasFDerivAt_id r).const_sub c
  have he := (hf (c-r)).hasFDerivAt.comp r ha
  have hd : (fderiv ℝ f (c-r)).comp (-(ContinuousLinearMap.id ℝ Velocity)) =
      -fderiv ℝ f (c-r) := by ext; simp
  rw [hd] at he
  exact he

theorem X_log_centeredProduct (hu : ContDiff ℝ ∞ u) (hp : ∀ x, 0 < u x)
    (c : Velocity) (j : Fin 3) (r : Velocity) :
    X j (fun x => log (centeredProduct u c x)) r =
      ⟪logGradient u (c+r) - logGradient u (c-r),rot j r⟫_ℝ := by
  have hd : Differentiable ℝ (logDensity u) :=
    (hu.log (fun x => (hp x).ne')).differentiable (by simp)
  have he : (fun x => log (centeredProduct u c x)) =
      fun x => logDensity u (c+x) + logDensity u (c-x) :=
    funext fun x => log_mul (hp _).ne' (hp _).ne'
  have hx := (along_plus hd c r).add (along_minus hd c r)
  simp only [Pi.add_def] at hx
  rw [he,X,hx.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,logGradient,gradient,
    inner_sub_left,toDual_symm_apply]
  exact (sub_eq_add_neg _ _).symm

theorem X_X_log_centeredProduct (hu : ContDiff ℝ ∞ u) (hp : ∀ x, 0 < u x)
    (c : Velocity) (i j : Fin 3) (r : Velocity) :
    X i (X j (fun x => log (centeredProduct u c x))) r =
      ⟪(logHessian u (c+r) + logHessian u (c-r)) (rot i r),rot j r⟫_ℝ +
      ⟪logGradient u (c+r) - logGradient u (c-r),rot j (rot i r)⟫_ℝ := by
  have hl : ContDiff ℝ ∞ (logDensity u) := hu.log (fun x => (hp x).ne')
  have hs : ContDiff ℝ ∞ (logGradient u) :=
    (toDual ℝ Velocity).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (hl.fderiv_right (m := ∞) (by simp))
  have hd := hs.differentiable (by simp)
  have hx := (along_plus hd c r).sub (along_minus hd c r)
  simp only [Pi.sub_def,sub_neg_eq_add] at hx
  have he := funext (X_log_centeredProduct hu hp c j)
  have hr : HasFDerivAt (rot j) (cross (axis j)).toContinuousLinearMap r :=
    (cross (axis j)).toContinuousLinearMap.hasFDerivAt
  rw [he,X,fderiv_inner_apply ℝ hx.differentiableAt hr.differentiableAt,hx.fderiv,hr.fderiv,
    add_comm]
  rfl


variable {ρ : Velocity → ℝ}

/-- The angular logarithmic Hessian estimate on every centered pair. -/
theorem Weight.centeredProduct_coercivity_of_expansion (h : Weight ρ)
    (hpoly : ∀ p ∈ coordinateAlgebra, EvenExpansion p)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ x, 0 < u x) (c : Velocity) :
    12 / 5 * (∑ j, avg ρ (fun r => centeredProduct u c r *
      (X j (fun x => log (centeredProduct u c x)) r) ^ 2)) ≤
    ∑ i, ∑ j, avg ρ (fun r => centeredProduct u c r *
      (X i (X j (fun x => log (centeredProduct u c x))) r) ^ 2) :=
  h.log_coercivity_of_expansion hpoly (centeredProduct_smooth hu c)
    (centeredProduct_pos hp c) (centeredProduct_even u c)

/-- The same inequality with the two angular derivatives expanded
into the spatial score and Hessian of the one-particle density. -/
theorem Weight.centeredProduct_estimate_of_expansion (h : Weight ρ)
    (hpoly : ∀ p ∈ coordinateAlgebra, EvenExpansion p)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ x, 0 < u x) (c : Velocity) :
    12 / 5 * (∑ j, avg ρ (fun r => centeredProduct u c r *
      ⟪logGradient u (c+r) - logGradient u (c-r),rot j r⟫_ℝ ^ 2)) ≤
    ∑ i, ∑ j, avg ρ (fun r => centeredProduct u c r *
      (⟪(logHessian u (c+r) + logHessian u (c-r)) (rot i r),rot j r⟫_ℝ +
        ⟪logGradient u (c+r) - logGradient u (c-r),rot j (rot i r)⟫_ℝ) ^ 2) := by
  have hi := h.centeredProduct_coercivity_of_expansion hpoly hu hp c
  simp_rw [X_X_log_centeredProduct hu hp,X_log_centeredProduct hu hp] at hi
  exact hi

end FengWangKac.Rotation
