import FengWangKac.WeakTimeMass

/-!
# Derivatives of the moment test

The frame represents the diffusion matrix without a differentiability
assumption on its square root. The Hessian contraction reduces to its
trace and the radial quadratic form.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac.MomentGrowth

open Bernstein

def power (k : ℕ) (v : Velocity) := bracket v ^ k

theorem power_smooth (k : ℕ) : ContDiff ℝ ∞ (power k) := by
  have hb : ContDiff ℝ ∞ bracket :=
    (contDiff_const.add (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)).sqrt
      (fun v => by dsimp; positivity)
  exact hb.pow k

theorem power_first (n : ℕ) (v p : Velocity) :
    fderiv ℝ (power (n+2)) v p = ((n:ℝ)+2) * bracket v ^ n * ⟪v,p⟫_ℝ := by
  have hv := bracket_pos v
  have hb : HasFDerivAt bracket ((1 / (2 * bracket v)) • (2 • innerSL ℝ v)) v :=
    ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add (1 : ℝ)).sqrt (by dsimp; positivity)
  have hd := ((hasDerivAt_id' (bracket v)).pow (n+2)).comp_hasFDerivAt v hb
  change HasFDerivAt (power (n+2)) _ v at hd
  rw [hd.fderiv]
  simp only [Nat.cast_add,Nat.cast_ofNat,mul_one,
    ContinuousLinearMap.smul_apply,smul_eq_mul,two_smul,
    ContinuousLinearMap.add_apply,show innerSL ℝ v p = ⟪v,p⟫_ℝ from rfl]
  rw [show n + 2 - 1 = n + 1 by omega,pow_succ]
  field_simp
  ring

theorem power_D (n : ℕ) (v p : Velocity) :
    D p (power (n+4)) v = ((n:ℝ)+4) * bracket v ^ (n+2) * ⟪v,p⟫_ℝ := by
  rw [D,power_first (n+2)]
  push_cast
  ring

theorem power_second (n : ℕ) (v p : Velocity) :
    directionalSecond (power (n+4)) v p =
      ((n:ℝ)+4) * (((n:ℝ)+2) * bracket v ^ n * ⟪v,p⟫_ℝ ^ 2 +
        bracket v ^ (n+2) * ‖p‖ ^ 2) := by
  have he : D p (power (n+4)) = fun x => (((n:ℝ)+4) * power (n+2) x) * ⟪x,p⟫_ℝ :=
    funext fun x => power_D n x p
  have h₁ := (power_smooth (n+2)).differentiable (by simp) v
  have h₂ : DifferentiableAt ℝ (fun x => ⟪x,p⟫_ℝ) v :=
    differentiableAt_id.inner ℝ (differentiableAt_const _)
  have h₃ : fderiv ℝ (fun x => ⟪x,p⟫_ℝ) v p = ‖p‖ ^ 2 := by
    change D p (fun x => ⟪id x,p⟫_ℝ) v = _
    rw [D_inner_const differentiableAt_id]
    simp [D,real_inner_self_eq_norm_sq]
  rw [directionalSecond_D (power_smooth _),he,D,
    fderiv_fun_mul (h₁.const_mul _) h₂,fderiv_const_mul h₁]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    power_first,h₃,power]
  ring

theorem power_laplacian (n : ℕ) (v : Velocity) (S : DiffusionFrame) :
    frameLaplacian S (power (n+4)) v =
      ((n:ℝ)+4) * (((n:ℝ)+2) * bracket v ^ n * frameQuadratic S v +
        bracket v ^ (n+2) * frameTrace S) := by
  simp only [frameLaplacian,power_second,frameQuadratic,frameTrace,← mul_sum,sum_add_distrib]

end FengWangKac.MomentGrowth
