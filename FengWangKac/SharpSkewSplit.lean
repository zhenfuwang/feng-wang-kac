import FengWangKac.SharpSkewMean
import FengWangKac.SharpDualColumn

/-! # Splitting the centered transport into the bounded remainder and one contraction -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Skew
open DualFlux

variable {N : ℕ} {f g ψ : Velocity → ℝ} {φ : Velocity → Velocity}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {G H l L : ℝ} {μ : Measure Velocity}

theorem transport_split (f : Velocity → ℝ) (φ : Velocity → Velocity) (v w : Velocity) :
    transport f φ (v,w) = remainder f φ (v,w) +
      contraction φ v w (logGradient f v) + ⟪φ v,A0 v (logGradient f v)⟫_ℝ := by
  simp only [transport,remainder,B,contraction,inner_add_right,inner_sub_right]
  ring

variable [IsProbabilityMeasure μ]

theorem row_split (hi : Integrable (fun w : Velocity => w) μ)
    (hb : Integrable (fun w => bracket w^8) μ) (h : FluxBounds f G H) (hc : Continuous φ)
    (v w : Velocity) :
    row μ (transport f φ) (v,w) = row μ (remainder f φ) (v,w) +
      contraction φ v (w - meanVelocity μ) (logGradient f v) := by
  have hr : Integrable (fun w => remainder f φ (v,w)) μ := by
    have hm : Measurable (fun y : Velocity => (v,y)) := measurable_const.prodMk measurable_id
    exact integrable_via_square ((remainder_measurable h hc).comp hm).aestronglyMeasurable
      (hb.const_mul (skewFactor G H * cost φ v)) (remainder_bound h φ v)
  have ht : Integrable (fun y => contraction φ v y (logGradient f v)) μ :=
    (contractionMap φ v (logGradient f v)).integrable_comp hi
  simp only [row,transport_split,contraction_mean hi φ v w,integral_add (hr.add'' ht)
    (integrable_const _),integral_add hr ht,integral_const,measureReal_univ_eq_one,one_smul]
  ring

theorem center_split (hi : Integrable (fun w : Velocity => w) μ)
    (hb : Integrable (fun w => bracket w^8) μ) (h : FluxBounds f G H) (hc : Continuous φ)
    (ht : Integrable (cost φ) μ)
    (hz : ∀ y, Integrable (fun x => contraction φ x y (logGradient f x)) μ ∧
      (∫ x, contraction φ x y (logGradient f x) ∂μ) = 0)
    (v w : Velocity) :
    center μ (transport f φ) (v,w) = center μ (remainder f φ) (v,w) +
      contraction φ v (w - meanVelocity μ) (logGradient f v) := by
  have hr := remainder_column h hc ht hb w
  obtain ⟨hu,he⟩ := hz (w-meanVelocity μ)
  simp only [center,row_split hi hb h hc,integral_add hr hu,he]
  ring

end FengWangKac.Sharp.Skew
