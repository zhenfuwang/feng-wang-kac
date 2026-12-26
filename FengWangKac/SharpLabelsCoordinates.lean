import FengWangKac.SharpLabelsRatio

/-!
# Test identities for likelihoods of a retained block

All ordered injections admit the same marginal density. Expressing it
in alternative measurable coordinates preserves its entropy and mass.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {m k : ℕ} {F : Configuration m → ℝ} {f : Velocity → ℝ}

theorem ratio_marginal (h : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hk : k ≤ m) (ι : Fin k ↪ Fin m)
    (g : Configuration k → ℝ) (hg : Test g) :
    (∫ V, labelRatio F f V * g (V ∘ ι) ∂law (hf.law : Measure Velocity) m) =
      ∫ X, labelRatio (marginalDensity hk F) f X * g X ∂law (hf.law : Measure Velocity) k := by
  rw [ratio_integral hf (fun V => g (V ∘ ι)),ratio_integral hf g]
  obtain ⟨C,hC⟩ := hg.bound
  let B := 1 + |C|
  have hb : 0 < B := by unfold B; positivity
  have ht (x) : ‖g x / B‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hb,div_le_one hb]
    exact (hC x).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  have he := h.all_marginals hF hf hk ι (fun x => g x / B) (hg.meas.div_const B) ht
  simp only [div_mul_eq_mul_div,integral_div] at he
  apply (div_left_inj' hb.ne').mp
  simpa only [mul_comm (g _)] using he

theorem ratio_coordinates (h : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hk : k ≤ m) (e : Configuration k ≃ᵐ α)
    (hp : MeasurePreserving e (law (hf.law : Measure Velocity) k) ν) :
    ∃ a : α → ℝ, Measurable a ∧ (∀ x, 0 ≤ a x) ∧ Integrable a ν ∧
      (∫ x, a x ∂ν) = 1 ∧ Integrable (fun x => a x * log (a x)) ν ∧
      (∫ x, a x * log (a x) ∂ν) = blockD F f k ∧
      ∀ (ι : Fin k ↪ Fin m) (g : α → ℝ), Test g →
        (∫ V, labelRatio F f V * g (e (V ∘ ι)) ∂law (hf.law : Measure Velocity) m) =
          ∫ x, a x * g x ∂ν := by
  let R := labelRatio (marginalDensity hk F) f
  let s := R ∘ e.symm
  obtain ⟨hn,hi,hm,ht,hu⟩ := ratio_properties (hF.marginal hf hk) hf
  have hs : Integrable s ν :=
    ((hp.symm _).integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  let a := fun x => max 0 (hs.aemeasurable.mk s x)
  have he : s =ᵐ[ν] a := by
    filter_upwards [hs.aemeasurable.ae_eq_mk,(hp.symm _).quasiMeasurePreserving.ae hn] with x hx hy
    exact hx.trans (max_eq_right ((show 0 ≤ s x from hy).trans_eq hx)).symm
  have he' : (fun x => s x * log (s x)) =ᵐ[ν] fun x => a x * log (a x) :=
    he.mono fun _ hx => congrArg (fun z => z * log z) hx
  refine ⟨a,measurable_const.max hs.aemeasurable.measurable_mk,fun x => le_max_left _ _,
    hs.congr he,?_,?_,?_,?_⟩
  · exact (integral_congr_ae he.symm).trans (((hp.symm _).integral_comp' R).trans hm)
  · exact (((hp.symm _).integrable_comp_emb e.symm.measurableEmbedding).mpr ht).congr he'
  · rw [blockD_eq hk]
    exact (integral_congr_ae he'.symm).trans
      (((hp.symm _).integral_comp' (fun x => R x * log (R x))).trans hu)
  intro ι g hg
  refine (ratio_marginal h hF hf hk ι _ (hg.comp e.measurable)).trans ?_
  refine Eq.trans ((hp.symm _).integral_comp' (fun x => R x * g (e x))).symm ?_
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [e.apply_symm_apply]
  exact congrArg (· * g x) hx

end FengWangKac.Sharp
