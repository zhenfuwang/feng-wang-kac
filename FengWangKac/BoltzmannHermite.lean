import FengWangKac.BoltzmannVelocityPolynomial
import FengWangKac.BoltzmannThermal

/-! # Polynomial multiples of a centered Maxwellian under differentiation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}

def Hermite (a : ℝ) (P : Velocity → ℝ) :=
  ∃ Q, VPoly Q ∧ P = fun y => Q y * thermal a 0 y

theorem thermal_hermite (a : ℝ) : Hermite a (thermal a 0) :=
  ⟨_,VPoly.const 1,by simp⟩

theorem centered_smooth (a : ℝ) : ContDiff ℝ ∞ (thermal a 0) := by
  rw [show thermal a 0 = fun y => thermalScale a * exp (-(1/(2*a))*‖y‖^2) by
    funext y; rw [thermal,bell,sub_zero]]
  exact contDiff_const.mul (contDiff_const.mul (contDiff_id.norm_sq ℝ)).exp

theorem centered_direction (a : ℝ) (z : Velocity) :
    D z (thermal a 0) = fun y => (-(1/(2*a))*2*⟪z,y⟫_ℝ) * thermal a 0 y := by
  funext y
  have h := (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (-(1/(2*a)))).exp.const_mul
    (thermalScale a))
  unfold D
  rw [show thermal a 0 = fun y => thermalScale a * exp (-(1/(2*a))*‖y‖^2) by
    funext y; rw [thermal,bell,sub_zero]]
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    smul_eq_mul,innerSL_apply,two_smul,real_inner_comm y z]
  ring

namespace Hermite

theorem smooth (h : Hermite a P) : ContDiff ℝ ∞ P := by
  obtain ⟨Q,hQ,rfl⟩ := h
  exact hQ.smooth.mul (centered_smooth a)

theorem deriv (h : Hermite a P) (z : Velocity) : Hermite a (D z P) := by
  obtain ⟨Q,hQ,rfl⟩ := h
  refine ⟨_,(hQ.deriv z).add (hQ.mul ((VPoly.const (-(1/(2*a))*2)).mul (VPoly.linear z))),?_⟩
  funext v
  rw [D_mul hQ.diff ((centered_smooth a).differentiable (by simp)),centered_direction]
  ring

theorem word (h : Hermite a P) (I : Word) : Hermite a (partialD I P) := by
  induction I with
  | nil => exact h
  | cons i I hi => exact hi.deriv _

theorem decay (h : Hermite a P) (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ y z : Velocity, ‖y-z‖ ≤ 1 → |P z| ≤ C * veil a y := by
  obtain ⟨Q,hQ,rfl⟩ := h
  obtain ⟨K,hK,hb⟩ := hQ.gaussian_growth (show 0 < 1/(4*a) by positivity)
  have ht := thermalScale_pos ha
  refine ⟨K * thermalScale a * exp (1/(4*a)),by positivity,?_⟩
  intro y z hy
  have h' := norm_add_le (y-z) z
  rw [sub_add_cancel] at h'
  have h₂ : ‖y‖^2 ≤ 2*‖z‖^2 + 2 := by
    nlinarith [sq_nonneg (‖z‖-1),sq_nonneg (‖y‖-‖z‖),norm_nonneg y,norm_nonneg z,
      pow_le_pow_left₀ (norm_nonneg y) (show ‖y‖ ≤ 1+‖z‖ by linarith) 2]
  rw [abs_mul,abs_of_pos ((thermal_density ha 0).pos z)]
  refine (mul_le_mul_of_nonneg_right (hb z) ((thermal_density ha 0).pos z).le).trans ?_
  rw [thermal,bell,sub_zero,veil,mul_mul_mul_comm,← Real.exp_add,mul_assoc (K * thermalScale a),
    ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  field_simp
  linarith

theorem square_decay (h : Hermite a P) (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ y, P y ^ 2 ≤ C * veil a y * thermal a 0 y := by
  obtain ⟨Q,hQ,rfl⟩ := h
  have h₂ : Hermite a (fun y => Q y * Q y * thermal a 0 y) := ⟨_,hQ.mul hQ,rfl⟩
  obtain ⟨C,hC,hb⟩ := h₂.decay ha
  refine ⟨C,hC,fun y => ?_⟩
  have he := (le_abs_self _).trans (hb y y (by simp))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he ((thermal_density ha 0).pos y).le)
  exact le_of_eq (by ring)

end Hermite

end FengWangKac.Boltzmann
