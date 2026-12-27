import FengWangKac.SharpBalanceCauchy

/-! # The centered transport column vanishes under the reference law -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}


theorem integrable_law_iff {b : Velocity → ℝ} (hf : PositiveDensity f) :
    Integrable b (hf.law : Measure Velocity) ↔ Integrable (fun v => b v * f v) := by
  change Integrable b (weighted volume f) ↔ _
  rw [integrable_weighted hf.integrable (ae_of_all _ fun v => (hf.pos v).le)]
  simp only [mul_comm]

theorem column_zero (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    Measurable (column μ f φ) ∧ Integrable (fun w => column μ f φ w * f w) ∧
    (∫ w, column μ f φ w * f w) = 0 := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  have hi := (metric_mean h t).1
  have hj := (bracket_power h.lower h.upper h.profile (by decide : 0 < 2)).1
  let T := Skew.transport f φ
  let U := Skew.row μ T
  have hm : Measurable U := Skew.measurable_row μ (Skew.measurable_transport h.flux t.cont)
  have hu : Integrable U (μ.prod μ) := by
    have hk := (hi.const_mul (3 * G + 5 * H)).mul_prod
      (hj.add'' (integrable_const (μ := μ) (∫ y, bracket y^2 ∂μ)))
    exact hk.mono' hm.aestronglyMeasurable
      (ae_of_all _ fun z => Skew.norm_row h.flux hj φ z.1 z.2)
  refine ⟨(hm.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable,
    (integrable_law_iff h.profile.toPositiveDensity).mp hu.integral_prod_right,?_⟩
  rw [← h.profile.toPositiveDensity.integral_law]
  change (∫ w, ∫ v, U (v,w) ∂μ ∂μ) = 0
  rw [← integral_integral_swap (f := fun v w => U (v,w)) hu]
  have he (v) : (∫ w, U (v,w) ∂μ) = 0 := by
    simp only [U,Skew.row,T]
    rw [integral_sub (Skew.integrable_transport (μ := μ) h.flux t.cont hj v) (integrable_const _)]
    simp
  simp only [he,integral_zero]

def colCost (l L G H : ℝ) :=
  (3*G + 5*H) * √(bracketCost l L 3) * (1 + bracketCost l L 2)

theorem colCost_nonneg (h : Frame l L G H p M r f P R A) : 0 ≤ colCost l L G H := by
  have := bracketCost_nonneg h.lower h.upper (by decide : 0 < 2)
  have := h.flux.gradient_nonneg
  have := h.flux.hessian_nonneg
  unfold colCost
  positivity

theorem column_le (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D) (w : Velocity) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    ‖column μ f φ w‖ ≤ colCost l L G H * √D * bracket w^2 := by
  intro μ
  obtain ⟨hi,ha⟩ := metric_mean h t
  obtain ⟨hj,hb⟩ := bracket_power h.lower h.upper h.profile (by decide : 0 < 2)
  have hp := h.flux.gradient_nonneg
  have hq := h.flux.hessian_nonneg
  have hk : 0 ≤ (∫ y, bracket y^2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
  have ht : bracket w^2 + (∫ y, bracket y^2 ∂μ) ≤
      (1+bracketCost l L 2)*bracket w^2 := by
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (hb.trans (le_mul_of_one_le_right (hk.trans hb)
      (one_le_pow₀ (bracket_ge_one _))))
  unfold column
  refine (norm_integral_le_of_norm_le ((hi.const_mul (3*G+5*H)).mul_const
    (bracket w^2 + ∫ y, bracket y^2 ∂μ)) (ae_of_all μ fun v =>
      Skew.norm_row h.flux hj φ v w)).trans ?_
  rw [integral_mul_const,integral_const_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) ht
    (by positivity) (by positivity)).trans_eq (by unfold colCost; ring)

end FengWangKac.Sharp.Balance
