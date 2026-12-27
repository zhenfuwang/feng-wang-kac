import FengWangKac.SharpDualTwistField
import FengWangKac.SharpFirstMajor

/-! # Integrable fourth powers of a centered affine charge per ordered pair -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {k : ℕ} {μ : Measure Velocity} {d : Layout N n k}


def twistPart (μ : Measure Velocity) (φ : Velocity → Velocity) (v w : Velocity) :=
  pullback v (twist φ (v,w) - ∫ y, twist φ (v,y) ∂μ)

theorem pullback_twist (φ : Velocity → Velocity) (v w : Velocity) :
    ‖pullback v (twist φ (v,w))‖ ≤ 2 * bracket w * ‖φ v‖ := by
  have hw := bracket_pos w
  refine le_of_sq_le_sq ((pullback_dual _ _).trans ((Skew.K_dual v w (φ v)).trans ?_))
    (by positivity)
  rw [mul_pow (2 * bracket w) ‖φ v‖]
  exact mul_le_mul_of_nonneg_left (metric_le_sq _ _) (sq_nonneg _)

variable [IsProbabilityMeasure μ]

theorem twistPart_meas (hc : Continuous φ) :
    Measurable (fun z : Velocity × Velocity => twistPart μ φ z.1 z.2) := by
  have hv : Continuous (fun z : Velocity × Velocity => pullback z.1 z.2) :=
    (contDiff_pullback.continuous.comp continuous_fst).clm_apply continuous_snd
  have ht := (twist_continuous hc).stronglyMeasurable
  have hu : Measurable (fun v => ∫ y, twist φ (v,y) ∂μ) :=
    (ht.integral_prod_right' (ν := μ)).measurable
  have hz := hv.measurable.comp (measurable_fst.prodMk
    (ht.measurable.sub (hu.comp measurable_fst)))
  simpa only [Function.comp_def,twistPart] using hz

theorem twistPart_norm (hc : Continuous φ) (hi : Integrable bracket μ)
    (hb : Integrable (fun w => bracket w^2) μ) (v w : Velocity) :
    ‖twistPart μ φ v w‖ ≤ 2 * (bracket w + ∫ y, bracket y ∂μ) * ‖φ v‖ := by
  rw [twistPart,map_sub,← (pullback v).integral_comp_comm (twist_int hc hb v),mul_add,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (pullback_twist φ v w) ?_)
  have ht := norm_integral_le_of_norm_le ((hi.const_mul 2).mul_const ‖φ v‖)
    (ae_of_all μ (pullback_twist φ v))
  rwa [integral_mul_const,integral_const_mul] at ht

private theorem mixed_fourth {x c y z : ℝ} (hz : 0 ≤ z) (h : z ≤ 2*(x+c)*y) :
    z^4 ≤ 128*(x^8 + c^8 + y^8) := by
  have hb := mul_le_mul_of_nonneg_right (First.add_fourth x c) (by positivity : 0 ≤ y^4)
  nlinarith only [pow_le_pow_left₀ hz h 4,hb,sq_nonneg (x^4-y^4),
    sq_nonneg (c^4-y^4),sq_nonneg (x^4),sq_nonneg (c^4)]

theorem twistPart_fourth (hc : Continuous φ) (hi : Integrable bracket μ)
    (hb : Integrable (fun w => bracket w^2) μ) (ip : Integrable P) (hp : 0 ≤ᵐ[volume] P)
    (i j : Fin N) (hx : Integrable (fun V => bracket (V j)^8 * P V))
    (hy : Integrable (fun V => ‖φ (V i)‖^8 * P V)) :
    Integrable (fun V => ‖twistPart μ φ (V i) (V j)‖^4 * P V) := by
  let c := ∫ y, bracket y ∂μ
  have ht : Measurable (fun V : Configuration N => (V i,V j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hm := (twistPart_meas (μ := μ) hc).comp ht
  refine (((hx.add'' (ip.const_mul (c^8))).add'' hy).const_mul 128).mono'
    ((hm.norm.pow_const 4).aestronglyMeasurable.mul ip.aestronglyMeasurable) ?_
  filter_upwards [hp] with V hv
  change 0 ≤ P V at hv
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖twistPart μ φ (V i) (V j)‖^4 * P V),
    ← add_mul,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mixed_fourth (norm_nonneg _) (twistPart_norm hc hi hb _ _)) hv

end FengWangKac.Sharp.DualFlux
