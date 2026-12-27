import FengWangKac.SharpDualTwistBlock
import FengWangKac.SharpDualColumn

/-! # A skew field on the first group and its affine moment -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {k : ℕ} {μ : Measure Velocity} {d : Layout N n k}


def twistRows (μ : Measure Velocity) (φ : Velocity → Velocity)
    (X Y : Configuration n) (i : Fin n) := fluctuation μ (twist φ) (X i) Y

def twistField (d : Layout N n k) (μ : Measure Velocity) (φ : Velocity → Velocity)
    (V : Configuration N) :=
  place (leading d) (twistRows μ φ (V ∘ Layout.first d) (V ∘ Layout.second d))

def twistCharge (μ : Measure Velocity) (φ : Velocity → Velocity)
    (W : Configuration (n+n)) :=
  let X := passive (finSumFinEquiv (m := n) (n := n)) W
  let Y := active (finSumFinEquiv (m := n) (n := n)) W
  modeSum X (twistRows μ φ X Y)

theorem twist_balance (d : Layout N n k) (μ : Measure Velocity) (φ : Velocity → Velocity)
    (V : Configuration N) :
    modeSum V (twistField d μ φ V) =
      twistCharge μ φ (passive (trailing d) V) := by
  simp only [twistField,mode_place,leading_active,twistCharge,trailing_first,trailing_second]

variable [IsProbabilityMeasure μ]

theorem twistRows_meas (hc : Continuous φ) :
    Measurable (fun z : Configuration n × Configuration n => twistRows μ φ z.1 z.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  have hu : Measurable (fun z : Configuration n × Configuration n => (z.1 i,z.2)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact ((fluctuation_meas (μ := μ) (n := n)
    (twist_continuous hc).stronglyMeasurable).comp_measurable hu).measurable

theorem twistField_meas (d : Layout N n k) (hc : Continuous φ) :
    Measurable (twistField d μ φ) := by
  have hu := (twistRows_meas (μ := μ) (n := n) hc).comp
    ((first_measurable d).prodMk (second_measurable d))
  have hv := (place_measurable (leading d)).comp hu
  simpa only [Function.comp_def,twistField] using hv

omit [IsProbabilityMeasure μ] in
theorem modeSum_continuous :
    Continuous (fun z : Configuration n × Configuration n => modeSum z.1 z.2) :=
  continuous_finset_sum _ fun i _ =>
    (contDiff_pullback.continuous.comp ((continuous_apply i).comp continuous_fst)).clm_apply
      ((continuous_apply i).comp continuous_snd)

theorem twistCharge_meas (hc : Continuous φ) :
    Measurable (twistCharge (n := n) μ φ) := by
  let e : Split (n+n) n n := finSumFinEquiv
  have hm := (passive_smooth e).continuous.measurable
  have hh := (twistRows_meas (μ := μ) hc).comp
    (hm.prodMk (active_smooth e).continuous.measurable)
  have ht := modeSum_continuous.measurable.comp (hm.prodMk hh)
  simpa only [Function.comp_def,twistCharge,e] using ht

theorem twist_int (hc : Continuous φ) (hb : Integrable (fun w => bracket w^2) μ)
    (v : Velocity) : Integrable (fun w => twist φ (v,w)) μ := by
  have ht := (twist_continuous hc).measurable.comp (measurable_const (a := v) |>.prodMk measurable_id)
  refine integrable_via_square ht.aestronglyMeasurable (hb.const_mul (4 * cost φ v)) ?_
  intro w
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le_raised v (twist φ (v,w))) 2).trans ?_
  rw [raiseDual_sq]
  exact (Skew.K_dual v w (φ v)).trans_eq (by unfold cost; ring)

theorem twistBlock_eq (hc : Continuous φ) (hb : Integrable (fun w => bracket w^2) μ)
    (X Y : Configuration n) :
    twistBlock μ φ X Y = ∑ i, dualSq (X i) (twistRows μ φ X Y i) := by
  refine sum_congr rfl fun i _ => ?_
  have he := (raiseDual (X i)).integral_comp_comm (twist_int hc hb (X i))
  rw [← raiseDual_sq,twistRows,fluctuation,fluctuation,map_smul,map_sum]
  simp only [map_sub,raisedTwist,← he]

end FengWangKac.Sharp.DualFlux
