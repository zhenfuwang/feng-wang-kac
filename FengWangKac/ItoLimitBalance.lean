import FengWangKac.ItoDampingLimit

/-! # Passage to the limit in the conditional phase identity -/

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

theorem Sound.limit [IsFiniteMeasure Q] {P : ℕ → Pair Ω E}
    (hp : ∀ n, Sound Q ℱ (P n)) (hu : FiniteEnergy Q p.1)
    (hf : Fast Q (fun n => (P n).1) p.1) (hm : Process ℱ p.2)
    (he : AtTimes Q (fun n => (P n).2) p.2) : Sound Q ℱ p := by
  refine ⟨hu,hm,hm.phase,hu.damping hm,?_⟩
  intro s t hs hst H hh
  have hv := he.weighted (fun n => (hp n).process) hs hst hh
  have hw := he.weighted (fun n => (hp n).process) hs le_rfl hh
  have hd := damping_limit hp hu hf hm he hs hst hh
  exact tendsto_nhds_unique ((hv.sub hw).congr (fun n => (hp n).balance.eq hs hst hh)) hd

end FengWangKac.Ito
