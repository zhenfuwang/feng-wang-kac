import FengWangKac.ItoWindow

/-! # Local integrability and bounded multipliers on the time half-line -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}

variable {E : Type*} [NormedAddCommGroup E] {f g : ℝ × Ω → E}

def Local (Q : Measure Ω) (f : ℝ × Ω → E) : Prop :=
  ∀ T : ℝ, 0 ≤ T → Integrable f (window Q 0 T)

namespace Local

theorem interval [IsFiniteMeasure Q] (hf : Local Q f) (hs : 0 ≤ s) (hst : s ≤ t) :
    Integrable f (window Q s t) :=
  (hf t (hs.trans hst)).mono_measure (window_mono Q hs le_rfl)

theorem add (hf : Local Q f) (hg : Local Q g) : Local Q (fun w => f w + g w) :=
  fun T ht => (hf T ht).add (hg T ht)

theorem sub (hf : Local Q f) (hg : Local Q g) : Local Q (fun w => f w - g w) :=
  fun T ht => (hf T ht).sub (hg T ht)

theorem norm (hf : Local Q f) : Local Q (fun w => ‖f w‖) :=
  fun T ht => (hf T ht).norm

theorem mono [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hf : Local Q f) (hg : Measurable g) (hb : ∀ w, ‖g w‖ ≤ ‖f w‖) : Local Q g :=
  fun T ht => (hf T ht).mono hg.aestronglyMeasurable (ae_of_all _ hb)

theorem bdd_mul {u v : ℝ × Ω → ℂ} (hv : Local Q v) (hu : Measurable u)
    (hb : ∀ w, ‖u w‖ ≤ B) : Local Q (fun w => u w * v w) :=
  fun T ht => (hv T ht).bdd_mul hu.aestronglyMeasurable ⟨B,hb⟩

theorem const_mul {v : ℝ × Ω → ℂ} (hv : Local Q v) (c : ℂ) :
    Local Q (fun w => c * v w) :=
  fun T ht => (hv T ht).const_mul _

end Local

end FengWangKac.Ito
