import FengWangKac.SharpLocalRowTest

/-!
# Logarithmic tests for each ordered pair
-/

noncomputable section
open MeasureTheory Real Set
namespace FengWangKac.Sharp.TwoLabels
open Rosenthal Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m : ℕ} {r : (Fin m → α) → ℝ} {a : α → ℝ} {b : α × α → ℝ} {U : Set α}

theorem row_observable (h : TwoLabels μ r a b) (hi : Integrable r (law μ m))
    (hn : 0 ≤ᵐ[law μ m] r) (hu : MeasurableSet U) (i j : Fin m) (hne : i ≠ j) :
    let g := fun X => r X * rowTest a b U (X i,X j)
    Integrable g (law μ m) ∧
    (∫ X, g X ∂law μ m) = (∫ z in U ×ˢ univ, row a b z ∂μ.prod μ) ∧
    ∀ᵐ X ∂law μ m, r X ≠ 0 → rowKernel a b (X i,X j) ≠ 0 := by
  intro g
  let e := fun X : Fin m → α => (X i,X j)
  have he : MeasurePreserving e (weighted (law μ m) r) (weighted (μ.prod μ) b) :=
    weighted_map hi hn h.int_b (ae_of_all _ h.nb)
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (h.two i j hne)
  have hg : Measurable (rowTest a b U) :=
    ((measurable_const.indicator hu).comp measurable_fst).mul h.kernel_meas.log
  obtain ⟨ht,ht'⟩ := h.row_test hu
  have hv := weighted_observable hi hn h.int_b (ae_of_all _ h.nb) he hg
  refine ⟨hv.1.mpr ht,hv.2.trans ht',?_⟩
  have hp : ∀ᵐ z ∂weighted (μ.prod μ) b, rowKernel a b z ≠ 0 := by
    apply (ae_withDensity_iff' h.int_b.aemeasurable.ennreal_ofReal).mpr
    filter_upwards with z hz
    have hpos := ENNReal.ofReal_pos.mp (lt_of_le_of_ne bot_le (Ne.symm hz))
    unfold rowKernel
    split
    · exact one_ne_zero
    next ha => exact div_ne_zero hpos.ne' ha
  have hx := (ae_withDensity_iff' hi.aemeasurable.ennreal_ofReal).mp
    (he.quasiMeasurePreserving.ae hp)
  filter_upwards [hx,hn] with X hX h0
  intro hne'
  exact hX (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne h0 (Ne.symm hne'))).ne'

end FengWangKac.Sharp.TwoLabels
