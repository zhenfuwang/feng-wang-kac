import FengWangKac.RotationCommutationRelative

/-!
# Rotation and differentiation in a separate center variable

The center derivative and the relative derivative are the directional
derivatives along (p,0) and (0,q). Smoothness on the product permits
their interchange, including through both derivatives of the trace.
-/

noncomputable section
open Finset
open scoped ContDiff

namespace FengWangKac.Rotation
open Bernstein

variable {L : Velocity → Velocity → ℝ}

namespace Commutation

def centerD (p : Velocity) (L : Velocity → Velocity → ℝ) (c r : Velocity) :=
  D p (fun y => L y r) c

theorem fstD (hL : ContDiff ℝ ∞ (Function.uncurry L)) (p c r : Velocity) :
    centerD p L c r = D (p,0) (Function.uncurry L) (c,r) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) c
  have hz := hasFDerivAt_const (𝕜 := ℝ) r c
  have hd := hL.differentiable (by simp) (c,r)
  exact DFunLike.congr_fun (hd.hasFDerivAt.comp c (f := fun y => (y,r))
    (hi.prodMk hz)).fderiv p

theorem sndD (hL : ContDiff ℝ ∞ (Function.uncurry L)) (p c r : Velocity) :
    D p (L c) r = D (0,p) (Function.uncurry L) (c,r) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) r
  have hz := hasFDerivAt_const (𝕜 := ℝ) c r
  have hd := hL.differentiable (by simp) (c,r)
  exact DFunLike.congr_fun (hd.hasFDerivAt.comp r (f := fun y => (c,y))
    (hz.prodMk hi)).fderiv p

theorem smooth_centerD (hL : ContDiff ℝ ∞ (Function.uncurry L)) (p : Velocity) :
    ContDiff ℝ ∞ (Function.uncurry (centerD p L)) := by
  have he : Function.uncurry (centerD p L) = D (p,0) (Function.uncurry L) :=
    funext fun z => fstD hL p z.1 z.2
  rw [he]
  exact smooth_D hL _

theorem smooth_slice (hL : ContDiff ℝ ∞ (Function.uncurry L)) (c : Velocity) :
    ContDiff ℝ ∞ (L c) :=
  hL.comp ((contDiff_const (c := c)).prodMk contDiff_id)

theorem mixed (hL : ContDiff ℝ ∞ (Function.uncurry L)) (p q c r : Velocity) :
    D q (centerD p L c) r = D p (fun y => D q (L y) r) c := by
  have he : Function.uncurry (centerD p L) = D (p,0) (Function.uncurry L) :=
    funext fun z => fstD hL p z.1 z.2
  let M := fun y z : Velocity => D q (L y) z
  have hm : Function.uncurry M = D (0,q) (Function.uncurry L) :=
    funext fun z => sndD hL q z.1 z.2
  have hs : ContDiff ℝ ∞ (Function.uncurry M) := by rw [hm]; exact smooth_D hL _
  change _ = centerD p M c r
  rw [sndD (smooth_centerD hL p),he,fstD hs,hm,D_comm hL.contDiffAt]

theorem double_mixed (hL : ContDiff ℝ ∞ (Function.uncurry L)) (p q c r : Velocity) :
    D q (centerD p (centerD p L) c) r = D p (D p (fun y => D q (L y) r)) c := by
  rw [mixed (smooth_centerD hL p)]
  have he : (fun y => D q (centerD p L y) r) = D p (fun y => D q (L y) r) :=
    funext fun y => mixed hL p q y r
  rw [he]

end Commutation
open Commutation

theorem X_center_variation (hL : ContDiff ℝ ∞ (Function.uncurry L))
    (i : Fin 3) (c r : Velocity) :
    X i (fun z => variation (fun y => L y z) c) r =
      linearVariation (fun y => L y r) (fun y => X i (L y) r) c := by
  have ha (j : Fin 3) := (smooth_slice (smooth_centerD hL (axis j)) c).differentiable
    (by simp) r
  have hb (j : Fin 3) := (smooth_slice (smooth_centerD (smooth_centerD hL (axis j))
    (axis j)) c).differentiable (by simp) r
  simp_rw [variation_eq,linear_eq]
  change D (rot i r) (fun z => ∑ j, (-centerD (axis j) (centerD (axis j) L) c z -
    (centerD (axis j) L c z)^2 / 2)) r = _
  rw [derivative ha hb]
  simp_rw [double_mixed hL,mixed hL]
  rfl

end FengWangKac.Rotation
