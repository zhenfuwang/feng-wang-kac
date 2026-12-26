import FengWangKac.KacFisherPropagationJensen
import FengWangKac.KacFisherPropagationStep
import FengWangKac.RotationJoint

/-!
# Fisher contraction in coordinates left fixed by the collision

The first variable can be the center velocity or any other particle's
velocity. The step acts only on the relative coordinate. Its derivatives
in the other variable satisfy the same resolvent equation.
-/

noncomputable section
open MeasureTheory Finset Real
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation
open Rotation Rotation.Commutation Bernstein

def family (s h : ℝ) (U : Velocity → Velocity → ℝ) (c : Velocity) :=
  resolvent s h (U c)

variable {U : Velocity → Velocity → ℝ} {s h : ℝ} {ρ : Velocity → ℝ}

theorem smooth_family (hs : 0 < s) (hU : ContDiff ℝ ∞ (Function.uncurry U)) (h : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (family s h U)) :=
  hU.sub (contDiff_const.mul (((rate_smooth hs).comp contDiff_snd).mul (smooth_joint_lap hU)))

theorem centerD_lap (hU : ContDiff ℝ ∞ (Function.uncurry U)) (p c r : Velocity) :
    D p (fun y => lap (U y) r) c = lap (centerD p U c) r := by
  let G := fun (i : Fin 3) y => X i (U y)
  have ha (i) : ContDiff ℝ ∞ (Function.uncurry (G i)) := smooth_joint_X hU i
  have hb (i) : DifferentiableAt ℝ (fun y => X i (G i y) r) c :=
    (smooth_first (L := fun y => X i (G i y)) (smooth_joint_X (ha i) i) r).differentiable
      (by simp) c
  have he (i) : X i (centerD p U c) = centerD p (G i) c :=
    funext fun z => mixed hU p (rot i z) c z
  unfold lap
  rw [D_sum hb]
  refine sum_congr rfl fun i _ => ?_
  rw [he]
  exact (mixed (ha i) p (rot i r) c r).symm

theorem centerD_family (hU : ContDiff ℝ ∞ (Function.uncurry U)) (s h : ℝ) (p c : Velocity) :
    centerD p (family s h U) c = resolvent s h (centerD p U c) := by
  funext r
  have ha := (smooth_first hU r).differentiable (by simp) c
  have hb : DifferentiableAt ℝ (fun y => lap (U y) r) c :=
    (smooth_first (L := fun y => lap (U y)) (smooth_joint_lap hU) r).differentiable (by simp) c
  have hx : DifferentiableAt ℝ (fun y => rate s r * lap (U y) r) c := hb.const_mul _
  have hy : DifferentiableAt ℝ (fun y => h * (rate s r * lap (U y) r)) c := hx.const_mul _
  change D p (fun y => U y r - h * (rate s r * lap (U y) r)) c = _
  rw [D,fderiv_fun_sub ha hy,ContinuousLinearMap.sub_apply,fderiv_const_mul hx,
    fderiv_const_mul hb,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,resolvent,← centerD_lap hU]
  rfl

def externalFisher (U : Velocity → Velocity → ℝ) (c r : Velocity) :=
  fisher (fun y => U y r) c

theorem external_avg (hw : Weight ρ) (hU : ContDiff ℝ ∞ (Function.uncurry U))
    (hp : ∀ c r, 0 < U c r) (c : Velocity) :
    avg ρ (externalFisher U c) =
      ∑ j, avg ρ (fun r => centerD (axis j) U c r ^ 2 / U c r) := by
  have hi (j) : Integrable (fun r => ρ r * (centerD (axis j) U c r ^ 2 / U c r)) :=
    hw.int_mul (((smooth_slice (smooth_centerD hU (axis j)) c).continuous.pow 2).div
      (smooth_slice hU c).continuous (fun r => (hp c r).ne'))
  unfold avg
  dsimp only
  rw [← integral_finset_sum _ (fun j _ => hi j)]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only
  rw [← mul_sum]
  refine congrArg (ρ r * ·) ?_
  let g := fun y => U y r
  have hd := (smooth_first hU r).differentiable (by simp)
  have he (j : Fin 3) : centerD (axis j) U c r = U c r * logGradient g c j := by
    change D (axis j) g c = _
    rw [← component,gradient_eq_density_smul_logGradient hd (fun y => hp y r)]
    rfl
  change ‖logGradient g c‖ ^ 2 * U c r = _
  rw [EuclideanSpace.norm_sq_eq,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [he,Real.norm_eq_abs,sq_abs]
  field_simp [(hp c r).ne']

theorem external_contraction (hw : Weight ρ) (hs : 0 < s) (hh : 0 ≤ h)
    (hU : ContDiff ℝ ∞ (Function.uncurry U)) (hp : ∀ c r, 0 < family s h U c r)
    (c : Velocity) :
    avg ρ (externalFisher U c) ≤ avg ρ (externalFisher (family s h U) c) := by
  have hp' (y) := resolvent_positive hs hh (smooth_slice hU y) (hp y)
  rw [external_avg hw hU hp',external_avg hw (smooth_family hs hU h) hp]
  refine sum_le_sum fun j _ => ?_
  rw [centerD_family hU]
  exact perspective_contraction hw hs hh (smooth_slice hU c) (hp c)
    (smooth_slice (smooth_centerD hU (axis j)) c)

theorem pair_contraction (hw : Weight ρ) (hs : 0 < s) (hh : 0 ≤ h)
    (hU : ContDiff ℝ ∞ (Function.uncurry U)) (hp : ∀ c r, 0 < family s h U c r)
    (he : ∀ c r, family s h U c (-r) = family s h U c r) (c : Velocity) :
    avg ρ (externalFisher U c) + avg ρ (fisher (U c)) ≤
      avg ρ (externalFisher (family s h U) c) + avg ρ (fisher (family s h U c)) :=
  add_le_add (external_contraction hw hs hh hU hp c)
    (fisher_resolvent hw hs hh (smooth_slice hU c) (hp c) (he c))

end FengWangKac.KacFisherPropagation
