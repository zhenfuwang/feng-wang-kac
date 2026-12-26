import FengWangKac.RotationWeight

/-!
# Compact weights invariant under rotations

All three factors are functions of the squared radius. This gives
both the symmetry and the zero angular derivative required by the
weighted spectral inequality.
-/

noncomputable section
open Real
open scoped ContDiff

namespace FengWangKac.Rotation

open Solid

variable {s : ℝ}

private theorem radial_tangent {g : ℝ → ℝ} (i : Fin 3) (r : Velocity)
    (h : DifferentiableAt ℝ g (rad r)) :
    X i (fun x => g (rad x)) r = 0 := by
  have hd := h.hasDerivAt.comp_hasFDerivAt r
    ((rad_smooth.differentiable (by simp) r).hasFDerivAt)
  rw [show (fun x => g (rad x)) = g ∘ rad from rfl, X,hd.fderiv,ContinuousLinearMap.smul_apply]
  exact (congrArg (fun t : ℝ => deriv g (rad r) • t) (X_rad i r)).trans (smul_zero _)

theorem cutoff_tangent (s : ℝ) (i : Fin 3) (r : Velocity) : X i (massCutoff s) r = 0 := by
  let g := fun t => smoothTransition (2 - √(1 + s^2*t) / 2)
  have hh : massCutoff s = fun x => g (rad x) := by
    ext x
    simp only [massCutoff,fluxCutoff,bracket,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs,g,rad]
  rw [hh]
  have hp : 1 + s^2 * rad r ≠ 0 := by unfold rad; positivity
  refine radial_tangent i r ?_
  have hc : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  have hd : DifferentiableAt ℝ (fun t : ℝ => 2 - √(1 + s^2*t) / 2) (rad r) := by
    fun_prop (disch := exact hp)
  exact (hc.differentiable le_rfl _).comp (rad r) hd

theorem Weight.mul {g h : Velocity → ℝ} (hg : Weight g) (hh : ContDiff ℝ ∞ h)
    (hp : ∀ x, 0 ≤ h x) (he : ∀ x, h (-x) = h x) (ht : ∀ i x, X i h x = 0) :
    Weight (fun x => g x * h x) := by
  refine ⟨hg.smooth.mul hh,hg.compact.mul_right,fun x => mul_nonneg (hg.nonneg x) (hp x),
    fun x => by rw [hg.even,he],fun i x => ?_⟩
  rw [X_mul i hg.smooth hh,hg.tangent,ht,zero_mul,mul_zero,add_zero]

theorem shell_weight (hs : 0 < s) : Weight (shell s) := by
  have hχ := MomentGrowth.cutoff_smooth s
  have hw : Weight (massCutoff s) := by
    refine ⟨hχ,massCutoff_compact hs,fun _ => fluxCutoff_nonneg _ _,?_,cutoff_tangent s⟩
    intro x
    simp [massCutoff,fluxCutoff,bracket]
  unfold shell
  simp only [sq (massCutoff s _)]
  apply (hw.mul hχ hw.nonneg hw.even hw.tangent).mul (core_smooth hs)
    (fun x => (core_pos hs x).le) (fun x => by simp [core])
  intro i x
  refine radial_tangent (g := fun t => (s+t)^(-5/2:ℝ)) i x ?_
  exact (differentiableAt_id.const_add s).rpow_const
    (Or.inl (show s + rad x ≠ 0 by unfold rad; positivity))

theorem kernel_weight (hs : 0 < s) : Weight (kernel s) := by
  have he : kernel s = fun x => shell s x * rad x := funext fun x => mul_comm _ _
  rw [he]
  exact (shell_weight hs).mul rad_smooth (fun x => sq_nonneg _)
    (fun x => by simp [rad]) X_rad

end FengWangKac.Rotation
