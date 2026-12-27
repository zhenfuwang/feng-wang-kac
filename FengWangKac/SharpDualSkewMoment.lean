import FengWangKac.SharpDualSkewRows

/-! # Conditional moments of skew-test averages at a fixed first velocity -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {e : Split N n m} {q : Configuration n → AffineMode}

def skewCost (l L G H : ℝ) (r : ℕ) :=
  copyCost r * skewFactor G H * eighthCost l L r

theorem skewCost_nonneg (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hr : 0 < r) :
    0 ≤ skewCost l L G H r :=
  mul_nonneg (mul_nonneg (copyCost_pos _).le (by unfold skewFactor; positivity))
    (Real.rpow_nonneg (bracketCost_nonneg hl hL (by omega)) _)

theorem skew_moment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {U : Velocity × Velocity → E}
    (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hn : 0 < n) (hr : 0 < r) (hu : StronglyMeasurable U)
    (v : Velocity) (hb : ∀ w, ‖U (v,w)‖^2 ≤ skewFactor G H * cost φ v * bracket w^8) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    Moment (law μ n) r (fun X => ‖fluctuation μ U v X‖^2)
      (skewCost l L G H r / n * cost φ v) := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  have hc : 0 ≤ skewFactor G H * cost φ v :=
    mul_nonneg (by unfold skewFactor; positivity) (metricSq_nonneg _ _)
  have ht := (eighth_moment hl hL hf hr).scale_left hc
  have hm := (hu.comp_measurable (measurable_const (a := v) |>.prodMk measurable_id)).norm.measurable
  have hx := ht.of_le (hm.pow_const 2).aemeasurable (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ hb)
  exact (average_moment hn hr hu v hx).enlarge (le_of_eq (by unfold skewCost; ring))

end FengWangKac.Sharp.DualFlux
