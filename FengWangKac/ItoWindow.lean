import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Integration on finite time intervals and sample spaces -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}

abbrev window (Q : Measure Ω) (s t : ℝ) : Measure (ℝ × Ω) :=
  (volume.restrict (Ioc s t)).prod Q

theorem window_time (Q : Measure Ω) (s t : ℝ) :
    ∀ᵐ w ∂window Q s t, w.1 ∈ Ioc s t :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

theorem window_sample {p : Ω → Prop} (h : ∀ᵐ x ∂Q, p x) :
    ∀ᵐ w ∂window Q s t, p w.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

variable [IsFiniteMeasure Q]

theorem window_split (Q : Measure Ω) [IsFiniteMeasure Q] (hsr : s ≤ r) (hrt : r ≤ t) :
    window Q s t = window Q s r + window Q r t := by
  have he : (volume : Measure ℝ).restrict (Ioc s t) =
      volume.restrict (Ioc s r) + volume.restrict (Ioc r t) := by
    rw [← Ioc_union_Ioc_eq_Ioc hsr hrt,Measure.restrict_union]
    · exact Set.disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy.1
    · exact measurableSet_Ioc
  unfold window
  rw [he,Measure.add_prod]

theorem window_mono (Q : Measure Ω) [IsFiniteMeasure Q] (has : a ≤ s) (hbt : t ≤ b) :
    window Q s t ≤ window Q a b := by
  refine Measure.le_iff.mpr fun D hD => ?_
  rw [Measure.prod_apply hD,Measure.prod_apply hD]
  exact lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc has hbt) le_rfl) le_rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ × Ω → E}

theorem window_integral (hst : s ≤ t) (hf : Integrable f (window Q s t)) :
    (∫ w, f w ∂window Q s t) = ∫ r in s..t, ∫ x, f (r,x) ∂Q := by
  rw [integral_prod _ hf,intervalIntegral.integral_of_le hst]

theorem window_add (hsr : s ≤ r) (hrt : r ≤ t) (hf : Integrable f (window Q s t)) :
    (∫ w, f w ∂window Q s t) = (∫ w, f w ∂window Q s r) + ∫ w, f w ∂window Q r t := by
  have hi := hf.mono_measure (window_mono Q le_rfl hrt)
  have hj := hf.mono_measure (window_mono Q hsr le_rfl)
  rw [window_split Q hsr hrt,integral_add_measure hi hj]

end FengWangKac.Ito
