import FengWangKac.RotationCommutation
import FengWangKac.RotationAngularTest

/-! # Joint smoothness in the center and relative variables -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.Rotation

open Commutation Bernstein

variable {L : Velocity → Velocity → ℝ}

def centerVariation (L : Velocity → Velocity → ℝ) (c r : Velocity) :=
  variation (fun y => L y r) c

theorem smooth_first (hL : ContDiff ℝ ∞ (Function.uncurry L)) (r : Velocity) :
    ContDiff ℝ ∞ (fun y => L y r) :=
  hL.comp (contDiff_id.prodMk (contDiff_const (c := r)))

theorem smooth_joint_X (hL : ContDiff ℝ ∞ (Function.uncurry L)) (i : Fin 3) :
    ContDiff ℝ ∞ (fun z : Velocity × Velocity => X i (L z.1) z.2) := by
  have he : (fun z : Velocity × Velocity => X i (L z.1) z.2) =
      fun z => fderiv ℝ (Function.uncurry L) z (0,rot i z.2) :=
    funext fun z => sndD hL (rot i z.2) z.1 z.2
  rw [he]
  exact (hL.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const.prodMk ((rot_smooth i).comp contDiff_snd))

theorem smooth_joint_lap (hL : ContDiff ℝ ∞ (Function.uncurry L)) :
    ContDiff ℝ ∞ (fun z : Velocity × Velocity => lap (L z.1) z.2) :=
  ContDiff.sum fun i _ => smooth_joint_X (L := fun c => X i (L c)) (smooth_joint_X hL i) i

theorem smooth_centerVariation (hL : ContDiff ℝ ∞ (Function.uncurry L)) :
    ContDiff ℝ ∞ (Function.uncurry (centerVariation L)) := by
  change ContDiff ℝ ∞ (fun z : Velocity × Velocity => variation (fun y => L y z.2) z.1)
  simp_rw [variation_eq]
  exact ContDiff.sum fun j _ => (smooth_centerD (smooth_centerD hL (axis j)) _).neg.sub
    (((smooth_centerD hL (axis j)).pow 2).div_const _)

theorem smooth_relativeVariation (hL : ContDiff ℝ ∞ (Function.uncurry L)) :
    ContDiff ℝ ∞ (fun z : Velocity × Velocity => variation (L z.1) z.2) := by
  let R := fun r c => L c r
  have hw : ContDiff ℝ ∞ (Prod.swap : Velocity × Velocity → Velocity × Velocity) :=
    contDiff_snd.prodMk contDiff_fst
  have hr : ContDiff ℝ ∞ (Function.uncurry R) := hL.comp hw
  change ContDiff ℝ ∞ (Function.uncurry (centerVariation R) ∘ Prod.swap)
  exact (smooth_centerVariation hr).comp hw

end FengWangKac.Rotation
