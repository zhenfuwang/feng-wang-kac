import FengWangKac.SharpDualSkewMoment
import FengWangKac.SharpDualThirdLayout
import FengWangKac.SharpDualInput

/-! # The sum of squared skew rows against an independent reserve -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {k : ℕ} {μ : Measure Velocity} {d : Layout N n k}


def twistBlock (μ : Measure Velocity) (φ : Velocity → Velocity) (X Y : Configuration n) :=
  ∑ i, ‖fluctuation μ (raisedTwist φ) (X i) Y‖^2

def weightedBlock (d : Layout N n k) (μ : Measure Velocity) (φ : Velocity → Velocity)
    (R : Configuration N → ℝ) (a : ℝ) (Z : Configuration k → ℝ) (V : Configuration N) :=
  R V ^ a * (twistBlock μ φ (V ∘ Layout.first d) (V ∘ Layout.second d) *
    Z (V ∘ Layout.last d)^2)

theorem block_nonneg (μ : Measure Velocity) (φ : Velocity → Velocity) (X Y : Configuration n) :
    0 ≤ twistBlock μ φ X Y := sum_nonneg fun _ _ => sq_nonneg _

theorem twistBlock_meas [IsProbabilityMeasure μ] (hc : Continuous φ) :
    Measurable (fun z : Configuration n × Configuration n => twistBlock μ φ z.1 z.2) := by
  refine Finset.measurable_sum univ fun i _ => ?_
  have hu : Measurable (fun z : Configuration n × Configuration n => (z.1 i,z.2)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  have ht := (fluctuation_meas (μ := μ) (n := n)
    (raisedTwist_continuous hc).stronglyMeasurable).comp_measurable hu
  exact ht.norm.measurable.pow_const 2

theorem twistBlock_moment (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hn : 0 < n) (hr : 0 < r) (h : FluxBounds f G H) (hc : Continuous φ)
    (X : Configuration n) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    Moment (law μ n) r (twistBlock μ φ X)
      (skewCost l L G H r / n * statistic (cost φ) univ X) := by
  intro μ
  unfold statistic
  rw [mul_sum]
  exact Moment.sum (f := fun i Y => ‖fluctuation μ (raisedTwist φ) (X i) Y‖^2)
    (W := fun i => skewCost l L G H r / n * cost φ (X i)) univ hr fun i =>
      skew_moment hl hL hf hn hr (raisedTwist_continuous hc).stronglyMeasurable (X i)
        (raisedTwist_bound h φ (X i))

theorem weightedBlock_merge (d : Layout N n k) (μ : Measure Velocity) (φ : Velocity → Velocity)
    (R : Configuration N → ℝ) (a : ℝ) (Z : Configuration k → ℝ) (z : Triple Velocity n k) :
    weightedBlock d μ φ R a Z (Layout.merge d z) = R (Layout.merge d z)^a *
      (twistBlock μ φ z.1 z.2.1 * Z z.2.2^2) := by
  rw [weightedBlock,show Layout.merge d z ∘ Layout.first d = z.1 from funext (Layout.merge_first d z),
    show Layout.merge d z ∘ Layout.second d = z.2.1 from funext (Layout.merge_second d z),
    show Layout.merge d z ∘ Layout.last d = z.2.2 from funext (Layout.merge_last d z)]

end FengWangKac.Sharp.DualFlux
