import FengWangKac.BernsteinBasic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Joint smoothness of the Bernstein test

The spatial derivative is the total derivative composed with the
inclusion of the velocity factor, restricted to the open half-space.
-/

noncomputable section
open Real Set InnerProductSpace
open scoped InnerProductSpace ContDiff Topology

namespace FengWangKac

variable {u : ℝ → Velocity → ℝ} {U t : ℝ}

namespace Bernstein

variable {g : ℝ × Velocity → ℝ}

theorem smooth_at (hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ univ)) (ht : 0 < t)
    (v : Velocity) : ContDiffAt ℝ ∞ g (t,v) :=
  hg.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩)

theorem smooth_space (hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ univ)) (ht : 0 < t) :
    ContDiff ℝ ∞ (fun x => g (t,x)) :=
  contDiffOn_univ.mp (hg.comp (contDiff_prodMk_right t).contDiffOn fun _ _ => ⟨ht,mem_univ _⟩)

theorem smooth_joint_gradient (hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Velocity => gradient (fun x => g (z.1,x)) z.2)
      (Ioi 0 ×ˢ univ) := by
  let i := ContinuousLinearMap.inr ℝ ℝ Velocity
  have he (z : ℝ × Velocity) (hs : z ∈ Ioi 0 ×ˢ (univ : Set Velocity)) :
      fderiv ℝ (fun x => g (z.1,x)) z.2 = (fderiv ℝ g z).comp i := by
    have hd := (smooth_at hg hs.1 z.2).differentiableAt (by simp)
    have hi : HasFDerivAt (fun w : Velocity => (z.1,w)) i z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    exact (hd.hasFDerivAt.comp z.2 hi).fderiv
  have hc := hg.fderiv_of_isOpen (m := ∞) (isOpen_Ioi.prod isOpen_univ) (by simp)
  have hsp : ContDiffOn ℝ ∞ (fun z : ℝ × Velocity => fderiv ℝ (fun x => g (z.1,x)) z.2)
      (Ioi 0 ×ˢ univ) := (hc.clm_comp (contDiffOn_const (c := i))).congr he
  exact (toDual ℝ Velocity).symm.contDiff.comp_contDiffOn hsp

end Bernstein

theorem smooth_score (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ioi 0 ×ˢ univ) :=
  Bernstein.smooth_joint_gradient (hu.log fun z hz => (hp z.1 hz.1 z.2).ne')

theorem smooth_bernsteinPsi (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (hy : ∀ t, 0 < t → ∀ v, 0 < bernsteinY U (u t) v) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Velocity => bernsteinPsi U (u z.1) z.2) (Ioi 0 ×ˢ univ) :=
  ((smooth_score hu hp).norm_sq ℝ).div
    (contDiffOn_const.sub (hu.log fun z hz => (hp z.1 hz.1 z.2).ne'))
    (fun z hz => (hy z.1 hz.1 z.2).ne')

end FengWangKac
