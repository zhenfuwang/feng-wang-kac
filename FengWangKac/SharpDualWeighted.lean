import FengWangKac.SharpDualComparison

/-! # Power-weighted Cauchy estimates under a particle density -/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.DualFlux
open Rosenthal

variable {N : ℕ} {P R : Configuration N → ℝ} {f : Velocity → ℝ}
  {hf : PositiveDensity f} {p B M : ℝ}

theorem volume_of_product {b : Configuration N → Prop} (hf : PositiveDensity f)
    (h : ∀ᵐ V ∂law (hf.law : Measure Velocity) N, b V) :
    ∀ᵐ V ∂volume, b V := by
  rw [show law (hf.law : Measure Velocity) N = weighted volume (tensorDensity f) from
    (hf.tensor_law N).symm,weighted] at h
  have hu := (ae_withDensity_iff'
    (tensorDensity_integrable (N := N) hf.integrable).aemeasurable.ennreal_ofReal).mp h
  filter_upwards [hu] with V hv
  exact hv (ENNReal.ofReal_pos.mpr (tensorDensity_pos hf.pos V)).ne'

theorem Likelihood.power (h : Likelihood hf P R)
    (hi : Integrable (powerDensity P (tensorDensity f) p)) :
    Integrable (fun V => R V ^ p) (law (hf.law : Measure Velocity) N) ∧
    (∫ V, R V ^ p ∂law (hf.law : Measure Velocity) N) =
      ∫ V, powerDensity P (tensorDensity f) p V := by
  have he : (fun V => R V ^ p) =ᵐ[law (hf.law : Measure Velocity) N]
      (fun V => labelRatio P f V ^ p) := by
    filter_upwards [h.repr] with V hv
    rw [hv]
  rw [integrable_congr he,integral_congr_ae he]
  exact ratio_power hf hi

theorem Likelihood.weighted (h : Likelihood hf P R)
    (hi : Integrable (powerDensity P (tensorDensity f) p))
    (hb : (∫ V, powerDensity P (tensorDensity f) p V) ≤ M)
    {x : Configuration N → ℝ} (hx : Measurable x)
    (ix : Integrable (fun V => R V ^ (2-p) * x V ^ 2) (law (hf.law : Measure Velocity) N))
    (bx : (∫ V, R V ^ (2-p) * x V ^ 2 ∂law (hf.law : Measure Velocity) N) ≤ B) :
    Integrable (fun V => x V * P V) ∧ (∫ V, x V * P V)^2 ≤ M * B := by
  obtain ⟨ip,ep⟩ := h.power hi
  have hp := ep.trans_le hb
  have ha := integral_nonneg_of_ae (h.pos.mono fun V hv => Real.rpow_nonneg hv p)
  have hc := integral_nonneg_of_ae (h.pos.mono fun V hv =>
    mul_nonneg (Real.rpow_nonneg hv (2-p)) (sq_nonneg (x V)))
  rw [← h.integrable,← h.integral]
  suffices hv : ∀ᵐ V ∂law (hf.law : Measure Velocity) N,
      0 ≤ R V ^ p ∧ 0 ≤ R V ^ (2-p) * x V ^ 2 ∧
      (R V * x V)^2 ≤ R V ^ p * (R V ^ (2-p) * x V ^ 2) by
    obtain ⟨it,ht⟩ := integral_cauchy_of_measurable ip (h.meas.mul hx).aemeasurable ix hv
    exact ⟨it,ht.trans (mul_le_mul hp bx hc (ha.trans hp))⟩
  filter_upwards [h.pos] with V hv
  change 0 ≤ R V at hv
  refine ⟨by positivity,by positivity,?_⟩
  rcases hv.eq_or_lt with hz|hz
  · rw [← hz,zero_mul,zero_pow (by decide : 2 ≠ (0:ℕ))]
    positivity
  rw [← mul_assoc,← Real.rpow_add hz,add_sub_cancel,Real.rpow_two,mul_pow]

end FengWangKac.Sharp.DualFlux
