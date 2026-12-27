import FengWangKac.BoltzmannConditionalProduction

/-! # Testing signed marginals with a possibly unbounded function -/

noncomputable section
open MeasureTheory Real Set Filter
namespace FengWangKac.Boltzmann

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [SFinite μ] [SFinite ν] {u v : α × β → ℝ} {a : α → ℝ}

def rowMean (ν : Measure β) (u : α × β → ℝ) (x : α) := ∫ y, u (x,y) ∂ν

theorem weighted_row (hu : Integrable (fun z => a z.1 * u z) (μ.prod ν)) :
    Integrable (fun x => a x * rowMean ν u x) μ ∧
      (∫ z, a z.1 * u z ∂μ.prod ν) = ∫ x, a x * rowMean ν u x ∂μ := by
  have he (x : α) : (∫ y, a x * u (x,y) ∂ν) = a x * rowMean ν u x := integral_const_mul _ _
  exact ⟨by simpa only [he] using hu.integral_prod_left,
    (integral_prod _ hu).trans (integral_congr_ae (ae_of_all _ he))⟩

theorem weighted_positive (hu : Integrable u (μ.prod ν)) (hn : ∀ᵐ z ∂μ.prod ν, 0 ≤ u z)
    (ha : Measurable a) (hi : Integrable (fun x => a x * rowMean ν u x) μ) :
    Integrable (fun z => a z.1 * u z) (μ.prod ν) := by
  refine (integrable_prod_iff
    ((ha.comp measurable_fst).aestronglyMeasurable.mul hu.1)).mpr ⟨?_,?_⟩
  · filter_upwards [hu.prod_right_ae] with x hx using hx.const_mul (a x)
  apply hi.norm.congr
  filter_upwards [Measure.ae_ae_of_ae_prod hn] with x hx
  have hp : 0 ≤ rowMean ν u x := integral_nonneg_of_ae hx
  simp only [Pi.mul_apply,Function.comp_apply,norm_mul,Real.norm_of_nonneg hp,integral_const_mul]
  exact congrArg (‖a x‖ * ·) (integral_congr_ae (hx.mono fun _ h =>
    (Real.norm_of_nonneg h).symm))

theorem weighted_signed (hu : Integrable u (μ.prod ν)) (hv : Integrable v (μ.prod ν))
    (hn : ∀ᵐ z ∂μ.prod ν, 0 ≤ u z + v z)
    (ha : Measurable a) (hb : Integrable (fun z => a z.1 * v z) (μ.prod ν)) :
    Integrable (fun z => a z.1 * u z) (μ.prod ν) ↔
      Integrable (fun x => a x * rowMean ν u x) μ := by
  refine ⟨fun hi => (weighted_row hi).1,fun hi => ?_⟩
  have hr : Integrable (fun x => a x * rowMean ν (u+v) x) μ := by
    apply (hi.add (weighted_row hb).1).congr
    filter_upwards [hu.prod_right_ae,hv.prod_right_ae] with x hx hy
    simp only [Pi.add_apply,rowMean,integral_add hx hy,mul_add]
  have hh := weighted_positive (hu.add hv) hn ha hr
  apply (hh.sub hb).congr
  filter_upwards with z
  simp only [Pi.sub_apply,Pi.add_apply,mul_add,add_sub_cancel_right]

end FengWangKac.Boltzmann
