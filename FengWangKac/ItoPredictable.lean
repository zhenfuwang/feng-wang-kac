import FengWangKac.ItoAttainedLimit

/-! # The predictable sigma algebra on the positive time axis -/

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

def rays (ℱ : Filtration ℝ mΩ) : Set (Set (ℝ × Ω)) :=
  {A | ∃ a : ℝ, 0 ≤ a ∧ ∃ D, MeasurableSet[ℱ a] D ∧ Ioi a ×ˢ D = A}

def predictable (ℱ : Filtration ℝ mΩ) := MeasurableSpace.generateFrom (rays ℱ)

theorem ray (ha : 0 ≤ a) (hd : MeasurableSet[ℱ a] D) :
    MeasurableSet[predictable ℱ] (Ioi a ×ˢ D) :=
  MeasurableSpace.measurableSet_generateFrom (show Ioi a ×ˢ D ∈ rays ℱ from ⟨a,ha,D,hd,rfl⟩)

theorem predictable_le (ℱ : Filtration ℝ mΩ) :
    predictable ℱ ≤ (inferInstance : MeasurableSpace (ℝ × Ω)) := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨a,_,D,hd,rfl⟩
  exact measurableSet_Ioi.prod (ℱ.le a _ hd)

theorem rays_pi (ℱ : Filtration ℝ mΩ) : IsPiSystem (rays ℱ) := by
  rintro _ ⟨a,ha,D,hd,rfl⟩ _ ⟨b,hb,F,hf,rfl⟩ _
  refine ⟨max a b,ha.trans (le_max_left _ _),D ∩ F,
    (ℱ.mono (le_max_left a b) _ hd).inter (ℱ.mono (le_max_right a b) _ hf),?_⟩
  ext w
  simp only [Set.mem_prod,mem_Ioi,mem_inter_iff,max_lt_iff]
  tauto

end FengWangKac.Ito
