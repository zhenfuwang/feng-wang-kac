import FengWangKac.SharpGhostMoment

/-!
# Auxiliary moments under domination, composition and independent products
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

namespace Moment

variable {f g : α → ℝ} {h : β → ℝ}

theorem of_le (hf : Moment μ r f B) (hg : AEMeasurable g μ)
    (hp : 0 ≤ᵐ[μ] g) (he : g ≤ᵐ[μ] f) : Moment μ r g B := by
  have hle : ∀ᵐ x ∂μ, g x ^ r ≤ f x ^ r :=
    (hp.and he).mono fun _ hx => pow_le_pow_left₀ hx.1 hx.2 _
  have hi : Integrable (fun x => g x ^ r) μ := by
    refine hf.integ.mono' (hg.pow_const r).aestronglyMeasurable ?_
    filter_upwards [hp,hle] with x hx hx'
    rwa [Real.norm_of_nonneg (pow_nonneg hx _)]
  exact ⟨hf.scale,hp,hg,hi,(integral_mono_ae hi hf.integ hle).trans hf.bound⟩

theorem enlarge (hf : Moment μ r f B) (he : B ≤ C) : Moment μ r f C :=
  ⟨hf.scale.trans he,hf.pos,hf.meas,hf.integ,hf.bound.trans (pow_le_pow_left₀ hf.scale he _)⟩

theorem scale_left (hf : Moment μ r f B) (hc : 0 ≤ C) :
    Moment μ r (fun x => C * f x) (C * B) := by
  refine ⟨mul_nonneg hc hf.scale,hf.pos.mono (fun _ hx => mul_nonneg hc hx),
    hf.meas.const_mul _,?_,?_⟩
  · simp_rw [mul_pow]
    exact hf.integ.const_mul _
  simp_rw [mul_pow]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.bound (pow_nonneg hc _)

theorem pull {T : β → α} (hf : Moment μ r f B) (ht : MeasurePreserving T ν μ) :
    Moment ν r (fun y => f (T y)) B := by
  refine ⟨hf.scale,ht.quasiMeasurePreserving.ae hf.pos,
    hf.meas.comp_quasiMeasurePreserving ht.quasiMeasurePreserving,
    ht.integrable_comp_of_integrable hf.integ,?_⟩
  have hi : AEStronglyMeasurable (fun x => f x ^ r) (ν.map T) :=
    ht.map_eq.symm ▸ hf.integ.aestronglyMeasurable
  rw [← integral_map ht.measurable.aemeasurable hi,ht.map_eq]
  exact hf.bound

theorem prod [SFinite μ] [SFinite ν] (hf : Moment μ r f B) (hh : Moment ν r h C) :
    Moment (μ.prod ν) r (fun z => f z.1 * h z.2) (B*C) := by
  have hp : ∀ᵐ z ∂μ.prod ν, 0 ≤ f z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hf.pos
  have hq : ∀ᵐ z ∂μ.prod ν, 0 ≤ h z.2 :=
    Measure.quasiMeasurePreserving_snd.ae hh.pos
  refine ⟨mul_nonneg hf.scale hh.scale,(hp.and hq).mono (fun _ hz => mul_nonneg hz.1 hz.2),
    (hf.meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hh.meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd),?_,?_⟩
  · simp_rw [mul_pow]
    exact hf.integ.mul_prod hh.integ
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun x => f x ^ r) (fun y => h y ^ r)]
  exact mul_le_mul hf.bound hh.bound (integral_nonneg_of_ae
    (hh.pos.mono fun _ hx => pow_nonneg hx _)) (pow_nonneg hf.scale _)

end Moment
end FengWangKac.Sharp.Ghost
