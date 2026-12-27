import FengWangKac.SharpDualAverage
import FengWangKac.SharpDualPolynomial
import FengWangKac.SharpDualFourth
import FengWangKac.SharpSkewRegularity
import FengWangKac.SharpSkewCenter

/-! # A common polynomial envelope for the two skew tests -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {e : Split N n m} {q : Configuration n → AffineMode}

def skewFactor (G H : ℝ) := 4 * (8 + 84*G + 20*H)^2

def twist (φ : Velocity → Velocity) (z : Velocity × Velocity) :=
  Skew.K z.1 z.2 (φ z.1)

def raisedTwist (φ : Velocity → Velocity) (z : Velocity × Velocity) :=
  raiseDual z.1 (twist φ z)

theorem twist_continuous (hc : Continuous φ) : Continuous (twist φ) :=
  Skew.K_smooth.continuous.clm_apply (hc.comp continuous_fst)

theorem raisedTwist_continuous (hc : Continuous φ) : Continuous (raisedTwist φ) :=
  continuous_raiseDual.comp (continuous_fst.prodMk (twist_continuous hc))

theorem remainder_measurable (h : FluxBounds f G H) (hc : Continuous φ) :
    Measurable (Skew.remainder f φ) :=
  (show Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ) from
    continuous_fst.inner continuous_snd).measurable.comp ((hc.measurable.comp measurable_fst).prodMk
      ((Skew.B_measurable h).sub Skew.divK_continuous.measurable))

theorem remainder_bound (h : FluxBounds f G H) (φ : Velocity → Velocity) (v w : Velocity) :
    ‖Skew.remainder f φ (v,w)‖^2 ≤ skewFactor G H * cost φ v * bracket w^8 := by
  obtain ⟨hb,hd,_⟩ := Skew.bounds h v w (φ v)
  have hx := dualSq_add v (Skew.B f v w) (-(Skew.divK v w))
  rw [show dualSq v (-Skew.divK v w) = dualSq v (Skew.divK v w) by
    rw [← raiseDual_sq,map_neg,norm_neg,raiseDual_sq],← sub_eq_add_neg] at hx
  rw [Skew.remainder,Real.norm_eq_abs,sq_abs]
  refine (dual_cauchy v _ _).trans ((mul_le_mul_of_nonneg_left
    (hx.trans (mul_le_mul_of_nonneg_left (add_le_add hb hd) zero_le_two))
    (metricSq_nonneg _ _)).trans_eq ?_)
  unfold skewFactor cost
  ring

theorem raisedTwist_bound (h : FluxBounds f G H) (φ : Velocity → Velocity) (v w : Velocity) :
    ‖raisedTwist φ (v,w)‖^2 ≤ skewFactor G H * cost φ v * bracket w^8 := by
  rw [raisedTwist,raiseDual_sq]
  refine (Skew.bounds h v w (φ v)).2.2.trans ?_
  unfold skewFactor cost
  have := metricSq_nonneg v (φ v)
  nlinarith only [show 0 ≤ (8+84*G+20*H)^2 * metricSq v (φ v) * bracket w^8 by positivity]

end FengWangKac.Sharp.DualFlux
