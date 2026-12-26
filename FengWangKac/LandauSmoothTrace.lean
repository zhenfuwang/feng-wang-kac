import FengWangKac.Initial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Spatial logarithmic derivatives at the initial time

For a positive density of class C² on the closed time half-space, both
spatial logarithmic derivatives extend continuously to time zero. The
spatial slices stay in the half-space even at its boundary, so the chain
rule there uses the total derivative within the half-space.
-/

noncomputable section
open Set InnerProductSpace Filter
open scoped ContDiff

namespace FengWangKac

private theorem spatial_derivative_on_half_space
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → Velocity → E} {k : WithTop ℕ∞}
    (hs : ContDiffOn ℝ (k + 1) (Function.uncurry u) (Ici 0 ×ˢ univ)) :
    ContDiffOn ℝ k (fun z : ℝ × Velocity => fderiv ℝ (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  let i := ContinuousLinearMap.inr ℝ ℝ Velocity
  have hud : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ (univ : Set Velocity)) :=
    (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hd := hs.differentiableOn (le_add_self : 1 ≤ k + 1)
  have hc := hs.fderivWithin (m := k) hud le_rfl
  apply (hc.clm_comp (contDiffOn_const (c := i))).congr
  intro z hz
  have hi : HasFDerivAt (fun w : Velocity => (z.1, w)) i z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  exact ((hd z hz).hasFDerivWithinAt.comp_hasFDerivAt_of_eq z.2 hi
    (Eventually.of_forall fun w => ⟨hz.1, mem_univ w⟩) rfl).fderiv

variable {f : ℝ → Velocity → ℝ}

/-- The velocity score is jointly C¹ up to the initial time. -/
theorem contDiffOn_logGradient_of_smooth
    (hs : ContDiffOn ℝ (1 + 1) (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < f t v) :
    ContDiffOn ℝ 1 (fun z : ℝ × Velocity => logGradient (f z.1) z.2) (Ici 0 ×ˢ univ) := by
  have hg : ContDiffOn ℝ (1 + 1) (Function.uncurry fun t => logDensity (f t))
      (Ici 0 ×ˢ univ) :=
    hs.log fun z hz => (hp z.1 hz.1 z.2).ne'
  exact (toDual ℝ Velocity).symm.contDiff.comp_contDiffOn (spatial_derivative_on_half_space hg)

/-- A jointly C² positive density has a continuous spatial log Hessian
on the entire closed time half-space. -/
theorem continuousOn_logHessian_of_smooth
    (hs : ContDiffOn ℝ (1 + 1) (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < f t v) :
    ContinuousOn (fun z : ℝ × Velocity => logHessian (f z.1) z.2) (Ici 0 ×ˢ univ) := by
  have hg : ContDiffOn ℝ (0 + 1) (Function.uncurry fun t => logGradient (f t))
      (Ici 0 ×ˢ univ) := by simpa only [zero_add] using contDiffOn_logGradient_of_smooth hs hp
  exact (spatial_derivative_on_half_space hg).continuousOn

end FengWangKac
