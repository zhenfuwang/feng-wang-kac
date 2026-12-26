import FengWangKac.SharpCommonJets
import FengWangKac.SharpCommonCalculus

/-! # Common derivatives of an independent product law -/

noncomputable section
open Real Finset
open scoped ContDiff
namespace FengWangKac.Sharp.Common
open Higher HigherBernstein Bernstein

variable {n : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}

theorem joint_derivative (h : Differentiable ℝ F) (i : Fin 3) :
    joint [i] F = D (fun _ => basis i) F := by
  let S : Velocity →L[ℝ] Configuration n :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ Velocity)
  funext V
  have hx := (S.hasFDerivAt (x := 0)).const_add V
  have he := ((h _).hasFDerivAt.comp 0 hx).fderiv
  change fderiv ℝ (F ∘ fun x => V + S x) 0 (basis i) = fderiv ℝ F V (fun _ => basis i)
  rw [he,ContinuousLinearMap.comp_apply,map_zero,add_zero]
  rfl

theorem joint_smooth (hf : ContDiff ℝ ∞ F) (I : Word) : ContDiff ℝ ∞ (joint I F) := by
  induction I with
  | nil => simpa using hf
  | cons i I ih =>
    rw [show i :: I = [i] ++ I from rfl,joint_append,joint_derivative
      (ih.differentiable (by simp))]
    exact smooth_D ih _

theorem product_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (tensorDensity (N := n) f) :=
  contDiff_prod (t := univ) (f := fun (j : Fin n) (V : Configuration n) => f (V j))
    fun j _ => hf.comp (contDiff_apply ℝ Velocity j)

theorem vary_smooth (hf : ContDiff ℝ ∞ F) (V : Configuration n) :
    ContDiff ℝ ∞ (vary F V) :=
  hf.comp (contDiff_pi.mpr fun _ => contDiff_const.add contDiff_id)

theorem log_product (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (I : Word) (V : Configuration n) (w : Velocity) :
    partialD I (logDensity (vary (tensorDensity f) V)) w =
      ∑ i, partialD I (logDensity f) (V i + w) := by
  have hg : ContDiff ℝ ∞ (logDensity f) := hf.log fun v => (hp v).ne'
  induction I generalizing w with
  | nil => exact Real.log_prod univ (fun i => f (V i + w)) fun i _ => (hp _).ne'
  | cons i I ih =>
    let G := partialD I (logDensity f)
    have hd := (HigherBernstein.smooth hg I).differentiable (by simp)
    have hu (j : Fin n) : DifferentiableAt ℝ (fun w => G (V j + w)) w :=
      (hd _).comp w (differentiableAt_const _ |>.add differentiableAt_id)
    rw [HigherBernstein.cons,funext ih,D,fderiv_fun_sum (fun j _ => hu j),
      ContinuousLinearMap.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [fderiv_comp_add_left]
    rfl

theorem logarithmic_product (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (I : Word) (V : Configuration n) :
    logarithmic (vary (tensorDensity f)) (fun _ => 0) I V =
      ∑ i, partialD I (logDensity f) (V i) := by
  simpa only [logarithmic,add_zero] using log_product hf hp I V 0

theorem normalized_product (f : Velocity → ℝ) (I : Word) (V : Configuration n) :
    normalized (vary (tensorDensity f)) (fun _ => 0) I V =
      joint I (tensorDensity f) V / tensorDensity f V := by
  have he : vary (tensorDensity f) V 0 = tensorDensity f V :=
    congrFun (joint_nil (tensorDensity f)) V
  rw [normalized,he,joint]

end FengWangKac.Sharp.Common
