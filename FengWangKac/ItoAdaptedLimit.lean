import FengWangKac.ItoSuccessive
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # Adapted limits at every fixed time -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

variable {Y : ℕ → ℝ → Ω → ℝ}

def AtTimes (Q : Measure Ω) (Y : ℕ → ℝ → Ω → ℝ) (M : ℝ → Ω → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ᵐ x ∂Q, Tendsto (fun n => Y n t x) atTop (𝓝 (M t x))

def limit (Y : ℕ → ℝ → Ω → ℝ) (t : ℝ) (x : Ω) : ℝ :=
  limUnder atTop (fun n => Y n t x)

theorem measurable_lim {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x => limUnder atTop (fun n => f n x)) :=
  (StronglyMeasurable.limUnder (l := atTop) (f := f)
    (fun n => (hf n).stronglyMeasurable)).measurable

theorem Process.limit (h : ∀ n, Process ℱ (Y n)) : Process ℱ (Ito.limit Y) := by
  constructor
  · exact (StronglyMeasurable.limUnder (l := atTop)
      (f := fun n => Function.uncurry (Y n)) (fun n => (h n).joint.stronglyMeasurable)).measurable
  · intro t ht
    exact measurable_lim (mΩ := ℱ t) (f := fun n => Y n t) (fun n => (h n).adapted t ht)
  intro x
  unfold Ito.limit
  exact (show Tendsto (fun n => Y n 0 x) atTop (𝓝 0) by
    simp_rw [fun n => (h n).zero]
    exact tendsto_const_nhds).limUnder_eq

theorem AtTimes.affine (h : AtTimes Q Y M) (L : ℝ → Ω → ℝ) (c : ℝ) :
    AtTimes Q (fun n => L + c • Y n) (L + c • M) := by
  intro t ht
  filter_upwards [h t ht] with x hx
  exact tendsto_const_nhds.add (hx.const_mul c)

end FengWangKac.Ito
