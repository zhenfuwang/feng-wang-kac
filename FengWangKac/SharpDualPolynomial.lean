import FengWangKac.SharpDualGaussian
import FengWangKac.SharpDualMoment
import FengWangKac.SharpGhostAnchor
import FengWangKac.SharpLocalWeighted

/-! # Polynomial moments for the auxiliary velocity of a skew test -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity}

def bracketCost (l L : ℝ) (n : ℕ) := polynomialCost l L n *
  ∫ v : Velocity, exp (-(l/2)*‖v‖^2)

theorem bracketCost_nonneg (hl : 0 < l) (hL : 0 < L) (hn : 0 < n) :
    0 ≤ bracketCost l L n :=
  mul_nonneg (polynomialCost_pos hl hL hn).le (integral_nonneg fun _ => (exp_pos _).le)

theorem bracket_power (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hn : 0 < n) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    Integrable (fun v => bracket v^n) μ ∧ (∫ v, bracket v^n ∂μ) ≤ bracketCost l L n := by
  intro μ
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hi := (gaussian_integrable_velocity (half_pos hl)).const_mul (polynomialCost l L n)
  have he := hf.upper.mono fun v hv => polynomial_gaussian hl hL hn v hv
  have hm := hb.measurable.pow_const n
  constructor
  · change Integrable _ (weighted volume f)
    rw [integrable_weighted hf.toPositiveDensity.integrable (ae_of_all _ fun v => (hf.pos v).le)]
    refine hi.mono' (hf.toPositiveDensity.integrable.aestronglyMeasurable.mul
      hm.aestronglyMeasurable) ?_
    filter_upwards [he] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (hf.pos v).le (pow_nonneg (bracket_pos _).le _)),mul_comm]
    exact hv
  · exact (density_comparison hf hm (fun v => pow_nonneg (bracket_pos v).le n) hi he).trans_eq
      (integral_const_mul _ _)

def eighthCost (l L : ℝ) (r : ℕ) := (bracketCost l L (8*r)) ^ (r:ℝ)⁻¹

theorem eighth_moment (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hr : 0 < r) :
    Moment (hf.toPositiveDensity.law : Measure Velocity) r (fun v => bracket v^8)
      (eighthCost l L r) := by
  have hn : 0 < 8*r := by omega
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have he := bracketCost_nonneg hl hL hn
  obtain ⟨hi,hu⟩ := bracket_power hl hL hf hn
  refine ⟨Real.rpow_nonneg he _,ae_of_all _ (fun v => pow_nonneg (bracket_pos v).le _),
    (hb.pow 8).aemeasurable,?_,?_⟩
  · simp only [← pow_mul]
    exact hi
  simp only [← pow_mul]
  rw [eighthCost,← Real.rpow_natCast,Real.rpow_inv_rpow he (by positivity)]
  exact hu

end FengWangKac.Sharp.DualFlux
