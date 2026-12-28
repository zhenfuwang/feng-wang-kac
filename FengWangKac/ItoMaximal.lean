import FengWangKac.ItoPair

/-! # Maximal linear families and the one-pair extension criterion -/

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

omit [BorelSpace E] [SecondCountableTopology E]

theorem Family.extend (h : Family Q ℱ S) : ∃ R, S ≤ R ∧ MaxFamily Q ℱ R := by
  refine zorn_le_nonempty₀ {R : Space Ω E | Family Q ℱ R} ?_ S h
  intro c hc hchain y hy
  refine ⟨sSup c,?_,fun z hz => le_sSup hz⟩
  intro p hp
  obtain ⟨z,hz,hp⟩ := (Submodule.mem_sSup_of_directed ⟨y,hy⟩ hchain.directedOn).mp hp
  exact (show Family Q ℱ z from hc hz) hp

theorem MaxFamily.sound (h : MaxFamily Q ℱ S) (hp : p ∈ S) : Sound Q ℱ p :=
  h.1 hp

theorem MaxFamily.insert (h : MaxFamily Q ℱ S)
    (he : ∀ q ∈ S, ∀ c : ℝ, Sound Q ℱ (q + c • p)) : p ∈ S := by
  have hf : Family Q ℱ (S ⊔ Submodule.span ℝ {p}) := by
    intro r hr
    obtain ⟨q,hq,z,hz,rfl⟩ := Submodule.mem_sup.mp hr
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact he q hq c
  exact (Submodule.span_singleton_le_iff_mem p S).mp
    (le_sup_right.trans (h.le_of_ge hf le_sup_left))

end FengWangKac.Ito
