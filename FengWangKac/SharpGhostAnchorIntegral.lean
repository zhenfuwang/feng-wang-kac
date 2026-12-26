import FengWangKac.SharpGhostAnchor
import FengWangKac.SharpGhostDouble

/-!
# Integrating anchored conditional moments
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}


variable [SFinite μ] [IsProbabilityMeasure ν]

theorem product_estimate {f : α × β → ℝ} {c : α → ℝ}
    (hm : AEStronglyMeasurable f (μ.prod ν))
    (hp : ∀ᵐ x ∂μ, ∀ᵐ t ∂ν, 0 ≤ f (x,t)) (hc : Integrable c μ)
    (h : ∀ᵐ x ∂μ, Integrable (fun t => f (x,t)) ν ∧ (∫ t, f (x,t) ∂ν) ≤ c x) :
    Integrable f (μ.prod ν) ∧ (∫ z, f z ∂μ.prod ν) ≤ ∫ x, c x ∂μ := by
  have hh : Integrable (fun x => ∫ t, f (x,t) ∂ν) μ := by
    refine hc.mono' hm.integral_prod_right' ?_
    filter_upwards [h,hp] with x hx hp
    rw [Real.norm_of_nonneg (integral_nonneg_of_ae hp)]
    exact hx.2
  have hi := nonneg_fubini hm hp (h.mono fun _ hx => hx.1) hh
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  exact integral_mono_ae hh hc (h.mono fun _ hx => hx.2)

theorem anchor_integral {g R : α × β → ℝ} {W : α → ℝ}
    (h : ∀ᵐ x ∂μ, Moment ν r (fun t => g (x,t)) (W x))
    (hm : AEMeasurable g (μ.prod ν))
    (hp : 0 ≤ᵐ[μ.prod ν] R) (hi : Integrable R (μ.prod ν))
    (hw : Integrable W μ)
    (hh : Integrable (fun x => (∫ t, R (x,t) ∂ν) * W x) μ)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    Integrable (fun z => R z ^ a * g z) (μ.prod ν) ∧
      (∫ z, R z ^ a * g z ∂μ.prod ν) ≤
        (∫ x, (∫ t, R (x,t) ∂ν) * W x ∂μ) + ∫ x, W x ∂μ := by
  rw [← integral_add hh hw]
  refine product_estimate ((hi.aemeasurable.pow_const a).mul hm).aestronglyMeasurable ?_
    (hh.add'' hw) ?_
  · filter_upwards [h,Measure.ae_ae_of_ae_prod hp] with x hx hp
    exact (hp.and hx.pos).mono fun _ ht => mul_nonneg (Real.rpow_nonneg ht.1 _) ht.2
  · filter_upwards [h,Measure.ae_ae_of_ae_prod hp,hi.prod_right_ae] with x hx hp hi
    simpa only [add_mul,one_mul] using hx.anchor hp hi ha hr har

end FengWangKac.Sharp.Ghost
