import FengWangKac.ItoStepJoin

/-! # Turning on a stochastic integral after a past event -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}

/-- Keep the increments after a deterministic time, on the selected event. -/
def cut (a : ℝ) (D : Set Ω) (p : Pair Ω E) : Pair Ω E :=
  ((Ioi a ×ˢ D).indicator p.1,
    fun t => if a < t then D.indicator (fun x => p.2 t x - p.2 a x) else 0)

omit mΩ [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem cut_before (D : Set Ω) (p : Pair Ω E) (ht : t ≤ a) :
    (cut a D p).2 t = 0 := if_neg (not_lt.mpr ht)

theorem cut_process_on (p : Pair Ω E) {x : Ω} (hx : x ∈ D) (ht : a ≤ t) :
    (cut a D p).2 t x = p.2 t x - p.2 a x := by
  rcases ht.eq_or_lt with rfl|hl
  · simp [cut]
  simp [cut,hl,hx]

theorem cut_process_off (a t : ℝ) (p : Pair Ω E) {x : Ω} (hx : x ∉ D) :
    (cut a D p).2 t x = 0 := by
  by_cases h : a < t <;> simp [cut,h,hx]

theorem cut_field_on (p : Pair Ω E) {x : Ω} (hx : x ∈ D) (ht : a < t) :
    (cut a D p).1 (t,x) = p.1 (t,x) := Set.indicator_of_mem (show (t,x) ∈ Ioi a ×ˢ D from ⟨ht,hx⟩) _

theorem cut_field_off (p : Pair Ω E) {x : Ω} (h : t ≤ a ∨ x ∉ D) :
    (cut a D p).1 (t,x) = 0 :=
  Set.indicator_of_notMem (fun h' => h.elim (fun ht => not_lt.mpr ht h'.1) (fun hx => hx h'.2)) _

end FengWangKac.Ito
