import FengWangKac.ItoWeight

/-! # Uniformly bounded adapted complex observables -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

structure Observable (ℱ : Filtration ℝ mΩ) (Z : ℝ → Ω → ℂ) : Prop where
  joint : Measurable (Function.uncurry Z)
  past : ∀ t, 0 ≤ t → Measurable[ℱ t] (Z t)
  bound : ∃ C : ℝ, ∀ t x, ‖Z t x‖ ≤ C

def Paths (Q : Measure Ω) (Z : ℝ → Ω → ℂ) : Prop :=
  ∀ᵐ x ∂Q, ContinuousOn (fun t => Z t x) (Ici 0)

namespace Observable

theorem weight (h : Observable ℱ Z) (ht : 0 ≤ t) : Weight ℱ t (Z t) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨h.past t ht,C,hC t⟩

theorem mul (h : Observable ℱ Y) (g : Observable ℱ Z) :
    Observable ℱ (fun t x => Y t x * Z t x) := by
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨B,hB⟩ := g.bound
  refine ⟨h.joint.mul g.joint,fun t ht => (h.past t ht).mul (g.past t ht),C*B,fun t x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC t x) (hB t x) (norm_nonneg _) ((norm_nonneg _).trans (hC t x))

theorem integrable_mul [IsFiniteMeasure Q] (h : Observable ℱ Z) (hh : Weight ℱ s H)
    (hs : 0 ≤ s) (hst : s ≤ t) : Integrable (fun x => H x * Z t x) Q :=
  ((hh.later hst).mul (h.weight (hs.trans hst))).integrable _

theorem sample (h : Observable ℱ Z) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun w : ℝ × Ω => Z (f w.1) w.2) :=
  h.joint.comp ((hf.comp measurable_fst).prodMk measurable_snd)

theorem local_mul (h : Observable ℱ Z) (hu : Local Q u) :
    Local Q (fun w => Z w.1 w.2 * u w) := by
  obtain ⟨C,hC⟩ := h.bound
  exact hu.bdd_mul h.joint (fun w => hC w.1 w.2)

end Observable

end FengWangKac.Ito
