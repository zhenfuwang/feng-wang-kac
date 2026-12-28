import FengWangKac.ItoLimitBalance

/-! # Closedness of the attainable fields in local mean square -/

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

theorem MaxFamily.closed (h : MaxFamily Q ℱ S) {P : ℕ → Pair Ω E}
    (hp : ∀ n, P n ∈ S) (hu : FiniteEnergy Q p.1)
    (hf : Fast Q (fun n => (P n).1) p.1) (hm : Process ℱ p.2)
    (he : AtTimes Q (fun n => (P n).2) p.2) : p ∈ S := by
  apply h.insert
  intro q hq c
  have hg := h.sound hq
  exact Sound.limit (P := fun n => q + c • P n)
    (fun n => h.sound (S.add_mem hq (S.smul_mem c (hp n))))
    (hg.field.add (hu.smul c)) (hf.affine q.1 c) (hg.process.add (hm.smul c)) (he.affine q.2 c)

theorem MaxFamily.attained (h : MaxFamily Q ℱ S)
    (hu : FiniteEnergy Q u) (ha : Approx Q S u) : Attained S u := by
  obtain ⟨P,hp,hf⟩ := ha.sequence h.1 hu
  let M := limit (fun n => (P n).2)
  have hm : Process ℱ M := Process.limit (fun n => (h.sound (hp n)).process)
  refine ⟨M,h.closed hp hu hf hm ?_⟩
  exact fun _ ht => Family.converge h.1 hp hu hf ht

end FengWangKac.Ito
