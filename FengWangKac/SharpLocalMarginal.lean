import FengWangKac.SharpLocalWeighted
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Recovering the one-label density from the two-label tests
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m : ℕ} {r : (Fin m → α) → ℝ} {a : α → ℝ} {b : α × α → ℝ}

omit [IsProbabilityMeasure μ] in
theorem LabelTests.first (h : LabelTests μ r a b) (hm : 2 ≤ m)
    (g : α → ℝ) (hg : Test g) :
    (∫ z, b z * g z.1 ∂μ.prod μ) = ∫ x, a x * g x ∂μ := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hn : i ≠ j := by simp [i,j]
  exact (h.two i j hn _ (hg.comp measurable_fst)).symm.trans (h.one i g hg)

theorem LabelTests.marginal (h : LabelTests μ r a b) (hm : 2 ≤ m) :
    ∀ᵐ x ∂μ, (∫ y, b (x,y) ∂μ) = a x := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ h.int_b.integral_prod_left h.int_a ?_
  intro U hu _
  let g := U.indicator (fun _ => (1:ℝ))
  have hg : Test g := by
    refine ⟨measurable_const.indicator hu,1,fun x => ?_⟩
    by_cases hx : x ∈ U <;> simp [g,hx]
  obtain ⟨C,hC⟩ := hg.bound
  have hi : Integrable (fun z => g z.1 * b z) (μ.prod μ) :=
    h.int_b.bdd_mul (hg.meas.comp measurable_fst).aestronglyMeasurable
      ⟨C,fun z => by rw [Real.norm_eq_abs]; exact hC z.1⟩
  have he := h.first hm g hg
  simp_rw [mul_comm _ (g _)] at he
  rw [integral_prod _ hi] at he
  dsimp only at he
  simp_rw [integral_const_mul] at he
  have hid (x : α) (v : α → ℝ) : g x * v x = U.indicator v x := by
    by_cases hx : x ∈ U <;> simp [g,hx]
  rw [← integral_indicator hu,← integral_indicator hu]
  simp_rw [← hid]
  exact he

theorem LabelTests.support (h : LabelTests μ r a b) (hm : 2 ≤ m)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ z, 0 ≤ b z) (hs : ∀ x y, b (x,y) = b (y,x)) :
    ∀ᵐ z ∂μ.prod μ, a z.1 * a z.2 = 0 → b z = 0 := by
  have hf := weighted_map h.int_b (ae_of_all _ hb) h.int_a (ae_of_all _ ha)
    measurable_fst (h.first hm)
  have hn : ∀ᵐ x ∂weighted μ a, a x ≠ 0 := by
    apply (ae_withDensity_iff' h.int_a.aemeasurable.ennreal_ofReal).mpr
    filter_upwards with x hx
    intro hz
    exact hx (by simp [hz])
  have he : ∀ᵐ z ∂μ.prod μ, a z.1 = 0 → b z = 0 := by
    have hh := (ae_withDensity_iff' h.int_b.aemeasurable.ennreal_ofReal).mp
      (hf.quasiMeasurePreserving.ae hn)
    filter_upwards [hh] with z hz
    intro ha'
    by_contra hne
    exact hz (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hb z) (Ne.symm hne))).ne' ha'
  filter_upwards [he,(Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae he]
    with z h₁ h₂
  intro hx
  rcases mul_eq_zero.mp hx with hx|hx
  · exact h₁ hx
  exact (hs z.1 z.2).trans (h₂ hx)

end FengWangKac.Sharp
