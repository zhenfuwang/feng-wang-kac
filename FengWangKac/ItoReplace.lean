import FengWangKac.ItoAgreement

/-! # Preservation of a maximal family under measurable modifications -/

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

variable [IsFiniteMeasure Q]

omit [BorelSpace E] [SecondCountableTopology E] [NormedSpace ℝ E] in
theorem Sound.modify (hp : Sound Q ℱ p) (hu : FiniteEnergy Q q.1) (hl : Process ℱ q.2)
    (he : ∀ t, 0 ≤ t → p.2 t =ᵐ[Q] q.2 t) (hd : ∀ T, 0 ≤ T → p.1 =ᵐ[window Q 0 T] q.1) :
    Sound Q ℱ q := by
  refine ⟨hu,hl,hp.balance.replace_phase hp.process hl he ?_⟩
  intro T ht
  filter_upwards [hd T ht] with w hw
  simp only [energy,hw]

theorem MaxFamily.modify (h : MaxFamily Q ℱ S) (hp : p ∈ S)
    (hu : FiniteEnergy Q q.1) (hl : Process ℱ q.2)
    (he : ∀ t, 0 ≤ t → p.2 t =ᵐ[Q] q.2 t) (hd : ∀ T, 0 ≤ T → p.1 =ᵐ[window Q 0 T] q.1) :
    q ∈ S := by
  apply h.insert
  intro z hz c
  have hg := h.sound hz
  have hb := h.sound (S.add_mem hz (S.smul_mem c hp))
  refine hb.modify (hg.field.add (hu.smul c)) (hg.process.add (hl.smul c)) ?_ ?_
  · intro t ht
    filter_upwards [he t ht] with x hx
    change z.2 t x + c * p.2 t x = z.2 t x + c * q.2 t x
    rw [hx]
  intro T ht
  filter_upwards [hd T ht] with w hw
  change z.1 w + c • p.1 w = z.1 w + c • q.1 w
  rw [hw]

end FengWangKac.Ito
