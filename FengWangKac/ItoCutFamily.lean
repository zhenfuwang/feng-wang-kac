import FengWangKac.ItoCutFormula

/-! # Stability under elementary predictable integrands -/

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

theorem MaxFamily.cut [IsFiniteMeasure Q] (h : MaxFamily Q ℱ S) (hp : p ∈ S)
    (ha : 0 ≤ a) (hd : MeasurableSet[ℱ a] D) : Ito.cut a D p ∈ S := by
  apply h.insert
  intro q hq c
  have hu := h.sound hp
  have hv := h.sound hq
  have hz := h.sound (S.add_mem hq (S.smul_mem c hp))
  have hi := hv.field.add ((hu.field.cut a (ℱ.le a _ hd)).smul c)
  have hm := hv.process.add ((hu.process.cut ha hd).smul c)
  have hw : Weight ℱ a (fun x => phase (-(c * p.2 a x))) :=
    ⟨measurable_phase.comp (measurable_const.mul (hu.process.adapted a ha)).neg,
      1,fun x => (norm_phase _).le⟩
  refine ⟨hi,hm,hv.balance.paste hz.balance hm.phase (hi.damping hm) ha hd hw
    (fun _ ht _ => wave_off p q c a (.inl ht))
    (fun _ ht _ => damping_off p q c a (.inl ht))
    (fun _ _ hx => wave_off p q c a (.inr hx))
    (fun _ _ hx => damping_off p q c a (.inr hx))
    (fun _ ht _ hx => wave_on p q c hx ht)
    (fun _ ht _ hx => damping_on p q c hx ht)⟩

end FengWangKac.Ito
