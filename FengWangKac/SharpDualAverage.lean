import FengWangKac.SharpDualMoment
import FengWangKac.SharpGhostAnchor

/-! # Centered empirical rows with a finite high moment -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity}

variable {μ : Measure Velocity} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {U : Velocity × Velocity → E}

def fluctuation (μ : Measure Velocity) (U : Velocity × Velocity → E)
    (v : Velocity) (X : Configuration n) :=
  (n:ℝ)⁻¹ • ∑ i, (U (v,X i) - ∫ w, U (v,w) ∂μ)

omit [CompleteSpace E] in
theorem fluctuation_meas (hu : StronglyMeasurable U) :
    StronglyMeasurable (fun z : Velocity × Configuration n => fluctuation μ U z.1 z.2) := by
  apply stronglyMeasurable_const.smul
  exact Finset.stronglyMeasurable_fun_sum
    (f := fun i (z : Velocity × Configuration n) => U (z.1,z.2 i) - ∫ w, U (z.1,w) ∂μ)
    univ fun i _ => (hu.comp_measurable (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))).sub
      (hu.integral_prod_right'.comp_measurable measurable_fst)

theorem average_moment (hn : 0 < n) (hr : 0 < r) (hu : StronglyMeasurable U) (v : Velocity)
    (h : Moment μ r (fun w => ‖U (v,w)‖^2) B) :
    Moment (law μ n) r (fun X => ‖fluctuation μ U v X‖^2) (copyCost r * B / n) := by
  let u (w) := U (v,w)
  have hm : StronglyMeasurable u := hu.comp_measurable (measurable_const.prodMk measurable_id)
  have hi : Integrable u μ := by
    refine ((integrable_const (1:ℝ)).add'' (h.first hr).1).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    change ‖u w‖ ≤ 1 + ‖u w‖^2
    nlinarith [sq_nonneg (‖u w‖ - 1)]
  have hw : Moment (law μ n) r (Ghost.weight (repeated n u)) (n*B) := by
    have ht := Moment.sum (f := fun i (X : Configuration n) => ‖u (X i)‖^2)
      (W := fun _ => B) univ hr fun i =>
        h.pull (measurePreserving_eval (fun _ : Fin n => μ) i)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using ht
  have hy := centered_moment (repeated_integrable hi n)
    (difference_moment hr (repeated_value hm n) hw)
  have hh := hy.scale_left (sq_nonneg (n:ℝ)⁻¹)
  rw [show ((n:ℝ)⁻¹)^2 * (copyCost r * (n*B)) = copyCost r * B / n by field_simp,
    repeated_integral hi] at hh
  simpa only [fluctuation,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,value,repeated,u] using hh

end FengWangKac.Sharp.DualFlux
