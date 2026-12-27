import FengWangKac.BoltzmannJumpTangent

/-! # Integrability and reversal of a weighted gain under the clock law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Jump

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {J : Jump μ} {F P B G U E A : α → ℝ} {L K a b c r s t : ℝ}

def gainFlux (J : Jump μ) (P U : α → ℝ) (z : α × Direction) :=
  U z.1 * (P (J.target z) / P z.1)

theorem Bounded.frequency_integrable (hb : J.Bounded L) (hi : Integrable U μ) :
    Integrable (fun x => J.frequency x * U x) μ :=
  hi.bdd_mul J.frequency_meas.aestronglyMeasurable ⟨L,fun x =>
    (Real.norm_of_nonneg (J.frequency_nonneg x)).trans_le (hb.bound x)⟩

namespace Update

variable (h : J.Update L P A)
include h

theorem gain_integrable (hi : Integrable U μ) (ha : Integrable (fun x => U x * A x) μ) :
    Integrable (fun x => U x * J.gainRatioIntegral P x) μ := by
  have he : (fun x => U x * J.gainRatioIntegral P x) =
      fun x => L * (U x * A x) - (L * U x - J.frequency x * U x) := by
    funext x
    rw [h.identity x]
    ring
  rw [he]
  exact (ha.const_mul L).sub ((hi.const_mul L).sub (h.bounded.frequency_integrable hi))

theorem gainFlux_integrable (hi : Integrable U μ) (ha : Integrable (fun x => U x * A x) μ) :
    Integrable (J.gainFlux P U) J.law := by
  rw [law_integrable]
  have hm : AEStronglyMeasurable (fun z => J.rate z * J.gainFlux P U z) (μ.prod surface) :=
    J.measurable.aestronglyMeasurable.mul (hi.aestronglyMeasurable.comp_fst.mul
    (((h.measurable.comp J.measurable_target).div (h.measurable.comp measurable_fst)).aestronglyMeasurable))
  have he (x : α) (σ : Direction) :
      J.rate (x,σ) * J.gainFlux P U (x,σ) =
        U x * (J.rate (x,σ) * (P (J.target (x,σ)) / P x)) := mul_left_comm _ _ _
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards with x
    change Integrable (fun σ => J.rate (x,σ) * J.gainFlux P U (x,σ)) surface
    simp_rw [he]
    exact (h.finite x).const_mul _
  change Integrable (fun x => ∫ σ, ‖J.rate (x,σ) * J.gainFlux P U (x,σ)‖ ∂surface) μ
  have hp (x : α) (σ : Direction) :
      0 ≤ J.rate (x,σ) * (P (J.target (x,σ)) / P x) :=
    mul_nonneg (J.nonneg _) (div_pos (h.pos _) (h.pos _)).le
  simp_rw [he,norm_mul (U _),Real.norm_of_nonneg (hp _ _),integral_const_mul]
  have hh := (h.gain_integrable hi ha).norm
  have hr (x : α) : 0 ≤ J.gainRatioIntegral P x := integral_nonneg (hp x)
  simp_rw [norm_mul,Real.norm_of_nonneg (hr _)] at hh
  exact hh

variable [SFinite μ]

theorem gainFlux_integral (hi : Integrable U μ) (ha : Integrable (fun x => U x * A x) μ) :
    (∫ z, J.gainFlux P U (J.flip z) ∂J.law) =
      ∫ x, U x * J.gainRatioIntegral P x ∂μ := by
  rw [J.balanced.integral_comp' (J.gainFlux P U),disintegrate (h.gainFlux_integrable hi ha)]
  simp_rw [gainFlux,mul_left_comm (J.rate _) (U _),integral_const_mul,gainRatioIntegral]

end Update

end Jump

end FengWangKac.Boltzmann
