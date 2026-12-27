import FengWangKac.BoltzmannWords

/-! # Velocity polynomials and arbitrarily small Gaussian losses -/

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

inductive VPoly : (Velocity → ℝ) → Prop
  | const (r : ℝ) : VPoly (fun _ => r)
  | linear (w : Velocity) : VPoly (fun v => ⟪w,v⟫_ℝ)
  | add {P Q} : VPoly P → VPoly Q → VPoly (fun v => P v + Q v)
  | mul {P Q} : VPoly P → VPoly Q → VPoly (fun v => P v * Q v)

namespace VPoly

theorem smooth (hp : VPoly P) : ContDiff ℝ ∞ P := by
  induction hp with
  | const => exact contDiff_const
  | linear w => exact (innerSL ℝ w).contDiff
  | add _ _ hi hj => exact hi.add hj
  | mul _ _ hi hj => exact hi.mul hj

theorem diff (hp : VPoly P) : Differentiable ℝ P := hp.smooth.differentiable (by simp)

theorem deriv (hp : VPoly P) (z : Velocity) : VPoly (D z P) := by
  induction hp with
  | const r =>
    rw [show D z (fun _ => r) = fun _ => (0:ℝ) by funext x; simp [D]]
    exact const _
  | linear w =>
    have he : D z (fun v => ⟪w,v⟫_ℝ) = fun _ => ⟪w,z⟫_ℝ := by
      funext v
      change fderiv ℝ (⇑(innerSL ℝ w)) v z = _
      rw [ContinuousLinearMap.fderiv]
      rfl
    rw [he]
    exact const _
  | @add P Q hp hq hi hj =>
    rw [show D z (fun v => P v + Q v) = fun v => D z P v + D z Q v from
      funext (D_add hp.diff hq.diff z)]
    exact hi.add hj
  | @mul P Q hp hq hi hj =>
    rw [show D z (fun v => P v * Q v) = fun v => D z P v * Q v + P v * D z Q v from
      funext (D_mul hp.diff hq.diff z)]
    exact (hi.mul hq).add (hp.mul hj)

private theorem linear_growth (hc : 0 < c) (v : Velocity) :
    ‖v‖ ≤ (1+c⁻¹) * exp (c*‖v‖^2) := by
  have h := Real.add_one_le_exp (c*‖v‖^2)
  have h₁ : 1 ≤ exp (c*‖v‖^2) := Real.one_le_exp_iff.mpr (by positivity)
  have h₂ : ‖v‖^2 ≤ c⁻¹ * exp (c*‖v‖^2) :=
    (le_inv_mul_iff₀ hc).mpr (by linarith)
  nlinarith [sq_nonneg (‖v‖-1)]

theorem gaussian_growth (hp : VPoly P) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |P v| ≤ C * exp (c*‖v‖^2) := by
  induction hp generalizing c with
  | const r =>
    exact ⟨|r|,abs_nonneg _,fun v => le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp_iff.mpr (by positivity))⟩
  | linear w =>
    refine ⟨‖w‖*(1+c⁻¹),by positivity,fun v => ?_⟩
    rw [mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (linear_growth hc v) (norm_nonneg _))
  | add hp hq hi hj =>
    obtain ⟨C,hC,he⟩ := hi hc
    obtain ⟨B,hB,hf⟩ := hj hc
    refine ⟨C+B,by positivity,fun v => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (he v) (hf v))
  | mul hp hq hi hj =>
    obtain ⟨C,hC,he⟩ := hi (half_pos hc)
    obtain ⟨B,hB,hf⟩ := hj (half_pos hc)
    refine ⟨C*B,by positivity,fun v => ?_⟩
    rw [abs_mul]
    refine (mul_le_mul (he v) (hf v) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm,← Real.exp_add,← add_mul,add_halves]

end VPoly

end FengWangKac.Boltzmann
