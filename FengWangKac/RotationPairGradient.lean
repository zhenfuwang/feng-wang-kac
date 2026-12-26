import FengWangKac.RotationCoercivityProduct
import FengWangKac.RotationCommutation
import FengWangKac.ReferenceEvolution

/-!
# The two gradients of the logarithm of the centered product

With velocities c+r and c-r the gradient in c is the sum of the
one-particle scores. The gradient in r is their difference. The
derivative of each gradient in its own variable is the same sum of
one-particle Hessians.
-/

noncomputable section
open Real InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Rotation

variable {f : Velocity → ℝ}

theorem centeredProduct_joint (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Function.uncurry (centeredProduct f)) :=
  (hf.comp (contDiff_fst.add contDiff_snd)).mul (hf.comp (contDiff_fst.sub contDiff_snd))

theorem centeredProduct_log_joint (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) :
    ContDiff ℝ ∞ (Function.uncurry (fun c r => log (centeredProduct f c r))) :=
  (centeredProduct_joint hf).log fun z => (centeredProduct_pos hp z.1 z.2).ne'

namespace Pair

theorem score_smooth (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) :
    ContDiff ℝ ∞ (logGradient f) :=
  Bernstein.smooth_gradient (hf.log fun v => (hp v).ne')

theorem shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Velocity → E} (hg : Differentiable ℝ g) (d x : Velocity) :
    HasFDerivAt (fun y => g (y+d)) (fderiv ℝ g (x+d)) x :=
  (hg (x+d)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const d)

theorem shift_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Velocity → E} (hg : Differentiable ℝ g) (c r : Velocity) :
    HasFDerivAt (fun y => g (c+y)) (fderiv ℝ g (c+r)) r :=
  (hg (c+r)).hasFDerivAt.comp r ((hasFDerivAt_id r).const_add c)

theorem reflect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Velocity → E} (hg : Differentiable ℝ g) (c r : Velocity) :
    HasFDerivAt (fun y => g (c-y)) (-fderiv ℝ g (c-r)) r := by
  have ha : HasFDerivAt (fun x : Velocity => c-x) (-(ContinuousLinearMap.id ℝ Velocity)) r :=
    (hasFDerivAt_id r).const_sub c
  have he := (hg (c-r)).hasFDerivAt.comp r ha
  have hd : (fderiv ℝ g (c-r)).comp (-(ContinuousLinearMap.id ℝ Velocity)) =
      -fderiv ℝ g (c-r) := by ext; simp
  rw [hd] at he
  exact he

theorem center_hasDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Velocity → E} (hg : Differentiable ℝ g) (c r : Velocity) :
    HasFDerivAt (fun y => g (y+r) + g (y-r))
      (fderiv ℝ g (c+r) + fderiv ℝ g (c-r)) c := by
  simpa only [Pi.add_def,← sub_eq_add_neg] using (shift hg r c).add (shift hg (-r) c)

theorem relative_hasDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Velocity → E} (hg : Differentiable ℝ g) (c r : Velocity) :
    HasFDerivAt (fun y => g (c+y) - g (c-y))
      (fderiv ℝ g (c+r) + fderiv ℝ g (c-r)) r := by
  simpa only [Pi.sub_def,sub_neg_eq_add] using (shift_left hg c r).sub (reflect hg c r)

end Pair

theorem logGradient_center (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (c r : Velocity) :
    logGradient (fun y => centeredProduct f y r) c =
      logGradient f (c+r) + logGradient f (c-r) := by
  have hd : Differentiable ℝ (logDensity f) := (hf.log (fun v => (hp v).ne')).differentiable
    (by simp)
  have he : logDensity (fun y => centeredProduct f y r) =
      fun y => logDensity f (y+r) + logDensity f (y-r) :=
    funext fun y => log_mul (hp _).ne' (hp _).ne'
  rw [logGradient,he,gradient,(Pair.center_hasDeriv hd c r).fderiv,map_add]
  rfl

theorem logGradient_relative (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (c r : Velocity) :
    logGradient (centeredProduct f c) r =
      logGradient f (c+r) - logGradient f (c-r) := by
  have hd : Differentiable ℝ (logDensity f) := (hf.log (fun v => (hp v).ne')).differentiable
    (by simp)
  have he : logDensity (centeredProduct f c) =
      fun y => logDensity f (c+y) + logDensity f (c-y) :=
    funext fun y => log_mul (hp _).ne' (hp _).ne'
  have hx := (Pair.shift_left hd c r).add (Pair.reflect hd c r)
  simp only [Pi.add_def,← sub_eq_add_neg] at hx
  rw [logGradient,he,gradient,hx.fderiv,map_sub]
  rfl

theorem gradient_centeredProduct (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (c r : Velocity) :
    gradient (centeredProduct f c) r =
      centeredProduct f c r • (logGradient f (c+r) - logGradient f (c-r)) := by
  rw [gradient_eq_density_smul_logGradient
    ((centeredProduct_smooth hf c).differentiable (by simp)) (centeredProduct_pos hp c),
    logGradient_relative hf hp]

end FengWangKac.Rotation
