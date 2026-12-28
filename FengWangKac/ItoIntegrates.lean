import FengWangKac.ItoStepError

/-! # Itô integration by mean-square limits of adapted sums -/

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

/-- On each finite horizon the same elementary sum approximates the integrand
in space-time and the stochastic integral in mean square at every time. -/
structure Integrates (Q : Measure Ω) (ℱ : Filtration ℝ mΩ) (M : ℝ → Ω → ℝ)
    (f : ℝ × Ω → ℝ) (L : ℝ → Ω → ℝ) : Prop where
  driver : Process ℱ M
  predictable_coeff : Measurable[predictable ℱ] f
  finite : FiniteEnergy Q f
  process : Process ℱ L
  approximation : ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∃ z ∈ sums ℱ M,
    Integrable (fun w => ‖z.1 w - f w‖^2) (window Q 0 T) ∧ error Q T z.1 f ≤ ε ∧
    ∀ t ∈ Icc 0 T, Integrable (fun x => (z.2 t x - L t x)^2) Q ∧
      (∫ x, (z.2 t x - L t x)^2 ∂Q) ≤ ε

variable [IsFiniteMeasure Q] {f : ℝ × Ω → ℝ}

theorem MaxFamily.integrates (h : MaxFamily Q ℱ S) (hp : (u,M) ∈ S)
    (hu : UnitField Q u) (hf : Measurable[predictable ℱ] f) (hi : FiniteEnergy Q f)
    (hl : (fun w => f w • u w,L) ∈ S) : Integrates Q ℱ M f L := by
  refine ⟨(h.sound hp).process,hf,hi,(h.sound hl).process,?_⟩
  intro T ht ε hε
  obtain ⟨p,hp',he⟩ := (h.approx_mul hp hf (h.sound hl).field).approx T ht ε hε
  obtain ⟨g,hg,heq⟩ := scalar_steps hp'
  have hm := h.elementary_le hp hp'
  have hc := h.1.unit_error hm hl hu heq ht
  refine ⟨(g,p.2),hg,hc.1,hc.2.trans_le he,fun t ht' => ?_⟩
  have hb := h.1.step_error hm hl ht'
  exact ⟨hb.1,hb.2.trans he⟩

theorem MaxFamily.exists_integral (h : MaxFamily Q ℱ S) (hp : (u,M) ∈ S)
    (hu : UnitField Q u) (hf : Measurable[predictable ℱ] f) (hi : FiniteEnergy Q f) :
    ∃ L, (fun w => f w • u w,L) ∈ S ∧ Integrates Q ℱ M f L := by
  have ha : Attained S u := ⟨M,hp⟩
  obtain ⟨L,hl⟩ := ha.product h hf (hu.product (h.sound hp).field.measurable hi)
  exact ⟨L,hl,h.integrates hp hu hf hi hl⟩

end FengWangKac.Ito
