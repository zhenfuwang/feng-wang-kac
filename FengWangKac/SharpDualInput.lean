import FengWangKac.SharpDualFourth
import FengWangKac.SharpDualFrame

/-! # One-particle input and its transport to the affine observable -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {e : Split N n m} {q : Configuration n → AffineMode}

structure Observable (P : Configuration N → ℝ) (f g : Velocity → ℝ)
    (φ : Velocity → Velocity) (D : ℝ) : Prop where
  positive : 1 ≤ N
  marginal : g =ᵐ[volume] oneVelocity positive P
  int : Integrable g
  mass : (∫ v, g v) = 1
  pos : ∀ v, 0 ≤ g v
  cont : Continuous φ
  cost_int : Integrable (fun v => cost φ v * (g v + f v))
  bound : (∫ v, cost φ v * (g v + f v)) ≤ D
  fourth : Integrable (fun v => ‖φ v‖^4 * g v)

theorem Observable.nonneg (t : Observable P f g φ D) (hf : PositiveDensity f) : 0 ≤ D :=
  (integral_nonneg fun v => mul_nonneg (metricSq_nonneg _ _)
    (add_nonneg (t.pos v) (hf.pos v).le)).trans t.bound

theorem Observable.budget (t : Observable P f g φ D) (h : Frame l L G H p M r f P R A) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    Integrable (cost φ) μ ∧ Budget (law μ N) R (fun i V => cost φ (V i)) D :=
  h.ratio.budget h.positive h.int h.pair.nonneg h.symm t.marginal t.int
    (cost_measurable t.cont) (fun _ => metricSq_nonneg _ _) t.pos t.cost_int t.bound

theorem Observable.mode_fourth (t : Observable P f g φ D) (h : Frame l L G H p M r f P R A)
    (i : Fin N) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    Integrable (fun V => ‖modeResponse μ φ (V i)‖^4 * P V) := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  let c := ∫ v, cost φ v ∂μ
  let K := farCost l L 1
  have hk : 0 ≤ K := farCost_nonneg h.lower h.upper (r := 1) zero_lt_one
  have hi : Integrable (fun v => ‖modeResponse μ φ v‖^4 * g v) := by
    have hx := ((t.int.const_mul (c^2)).add'' t.fourth).const_mul (8*K^2)
    refine hx.mono' (((modeResponse_measurable t.cont.measurable).norm.pow_const
      4).aestronglyMeasurable.mul t.int.aestronglyMeasurable) ?_
    filter_upwards with v
    have hv := modeResponse_square h.lower h.upper h.profile t.cont.measurable (t.budget h).1 v
    have hb : ‖modeResponse μ φ v‖^2 ≤ 2 * (c + ‖φ v‖^2) * K :=
      hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (metric_le_sq _ _)) zero_le_two) hk)
    have ha : ‖modeResponse μ φ v‖^4 ≤ 8*K^2 * (c^2 + ‖φ v‖^4) := by
      nlinarith only [pow_le_pow_left₀ (sq_nonneg _) hb 2,sq_nonneg (K*(c-‖φ v‖^2))]
    have hg := t.pos v
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖modeResponse μ φ v‖^4 * g v),
      ← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha hg
  exact (First.label_moment h.positive h.int h.pair.nonneg h.symm t.marginal
    ((modeResponse_measurable t.cont.measurable).norm.pow_const 4) hi i).1

end FengWangKac.Sharp.DualFlux
