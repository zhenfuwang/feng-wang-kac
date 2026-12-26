import FengWangKac.ShortLogDual
import FengWangKac.ShortFisherFlux

/-!
# Divergence terms for moving logarithmic tests

The two factors trade places between the flux and the heat equation.
Only the product of the two bounds must be integrable.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.ShortLog

variable {f : Velocity → ℝ} {X : Velocity → Velocity} {A B : Velocity → ℝ}

theorem div_integral (hd : Differentiable ℝ f) (hx : Differentiable ℝ X)
    (hf : ∀ x, ‖f x‖ ≤ A x ∧ ‖gradient f x‖ ≤ A x)
    (hX : ∀ x, ‖X x‖ ≤ B x ∧ ‖fderiv ℝ X x‖ ≤ B x)
    (hi : Integrable (fun x => A x * B x)) :
    Integrable (velocityDivergence (fun x => f x • X x)) ∧
    (∫ x, velocityDivergence (fun y => f y • X y) x) = 0 := by
  have hz := hd.smul hx
  refine integral_velocityDivergence hz ?_ ?_
  · refine hi.mono' hz.continuous.aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_smul]
    exact mul_le_mul (hf v).1 (hX v).1 (norm_nonneg _) ((norm_nonneg _).trans (hf v).1)
  · refine (hi.add hi).mono' (measurable_fderiv ℝ _).norm.aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_norm,fderiv_fun_smul (hd v) (hx v)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply,
      ← show ‖gradient f v‖ = ‖fderiv ℝ f v‖ from (toDual ℝ Velocity).symm.norm_map _]
    have hp := (norm_nonneg _).trans (hf v).1
    exact add_le_add (mul_le_mul (hf v).1 (hX v).2 (norm_nonneg _) hp)
      (mul_le_mul (hf v).2 (hX v).1 (norm_nonneg _) hp)

def cost (f : Velocity → ℝ) (v : Velocity) :=
  ‖logGradient f v‖ ^ 2 / bracket v ^ 4

def lower (f : Velocity → ℝ) (c C : ℝ) : Prop :=
  ∀ v p, ∀ b : ℝ, |b| ≤ 1 →
    c * cost f v - C * (bracket v ^ 4 * (1+‖p‖^2)) ≤
      ⟪logGradient f v - p,meanFlux f v⟫_ℝ - b * ⟪p,logGradient f v⟫_ℝ

theorem lower_rate {ρ : Velocity → ℝ} {c C b : ℝ}
    (hl : lower f c C) (hf : Differentiable ℝ (logDensity f))
    (hx : Differentiable ℝ (meanFlux f)) (hr : Differentiable ℝ ρ)
    (hd : Differentiable ℝ (gradient ρ)) (hb : |b| ≤ 1) (v : Velocity) (hp : 0 < ρ v) :
    c * (cost f v * ρ v) -
        C * (bracket v ^ 4 * ρ v + bracket v ^ 4 * (‖gradient ρ v‖ ^ 2 / ρ v)) ≤
      meanDefect f v * ρ v + b * (logDensity f v * velocityDivergence (gradient ρ) v) -
        velocityDivergence (fun x => ρ x • meanFlux f x) v -
        b * velocityDivergence (fun x => logDensity f x • gradient ρ x) v := by
  have h := mul_le_mul_of_nonneg_right (hl v ((ρ v)⁻¹ • gradient ρ v) b hb) hp.le
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le)] at h
  rw [velocityDivergence_smul (hr v) (hx v),velocityDivergence_smul (hf v) (hd v),meanDefect,
    real_inner_comm (logGradient f v) (meanFlux f v),
    real_inner_comm (gradient ρ v) (gradient (logDensity f) v)]
  unfold logGradient at h ⊢
  field_simp at h ⊢
  linarith only [h]

end FengWangKac.ShortLog
