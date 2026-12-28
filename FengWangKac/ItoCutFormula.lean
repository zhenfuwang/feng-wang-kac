import FengWangKac.ItoPaste

/-! # The phase correction at the activation time -/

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

omit mΩ [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem wave_off (p q : Pair Ω E) (c a : ℝ) {x : Ω} (h : t ≤ a ∨ x ∉ D) :
    wave (q + c • cut a D p).2 t x = wave q.2 t x := by
  have hz : (cut a D p).2 t x = 0 := by
    rcases h with hl|hx
    · rw [cut_before D p hl]
      rfl
    exact cut_process_off a t p hx
  change phase (q.2 t x + c * (cut a D p).2 t x) = _
  rw [hz,mul_zero,add_zero]
  rfl

theorem damping_off (p q : Pair Ω E) (c a : ℝ) {x : Ω} (h : t ≤ a ∨ x ∉ D) :
    damping (q + c • cut a D p).2 (energy (q + c • cut a D p).1) (t,x) =
      damping q.2 (energy q.1) (t,x) := by
  have he : (q + c • cut a D p).1 (t,x) = q.1 (t,x) := by
    change q.1 (t,x) + c • (cut a D p).1 (t,x) = _
    rw [cut_field_off p h,smul_zero,add_zero]
  simp only [damping,wave_off p q c a h,energy,he]

theorem wave_on (p q : Pair Ω E) (c : ℝ) {x : Ω} (hx : x ∈ D) (ht : a ≤ t) :
    wave (q + c • cut a D p).2 t x =
      phase (-(c * p.2 a x)) * wave (q + c • p).2 t x := by
  change phase (q.2 t x + c * (cut a D p).2 t x) =
    _ * phase (q.2 t x + c * p.2 t x)
  rw [cut_process_on p hx ht,← phase_add]
  congr 1
  ring

theorem damping_on (p q : Pair Ω E) (c : ℝ) {x : Ω} (hx : x ∈ D) (ht : a < t) :
    damping (q + c • cut a D p).2 (energy (q + c • cut a D p).1) (t,x) =
      phase (-(c * p.2 a x)) * damping (q + c • p).2 (energy (q + c • p).1) (t,x) := by
  have he : (q + c • cut a D p).1 (t,x) = (q + c • p).1 (t,x) := by
    change q.1 (t,x) + c • (cut a D p).1 (t,x) = q.1 (t,x) + c • p.1 (t,x)
    rw [cut_field_on p hx ht]
  simp only [damping,wave_on p q c hx ht.le,energy,he,mul_assoc]

end FengWangKac.Ito
