import FengWangKac.ItoPredictableProduct

/-! # Recovering the scalar coefficients of elementary stochastic sums -/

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

/-- The elementary scalar integral of a predictable step function against a driver. -/
def sums (ℱ : Filtration ℝ mΩ) (M : ℝ → Ω → ℝ) : Space Ω ℝ :=
  elementary ℱ (fun _ => 1,M)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem scalar_steps (hq : q ∈ elementary ℱ p) :
    ∃ f, (f,q.2) ∈ sums ℱ p.2 ∧ ∀ w, q.1 w = f w • p.1 w := by
  refine elementary_induction (P := fun z => ∃ f, (f,z.2) ∈ sums ℱ p.2 ∧
    ∀ w, z.1 w = f w • p.1 w) hq ?_ ?_ ?_ ?_
  · intro a ha D hd
    refine ⟨(Ioi a ×ˢ D).indicator (fun _ => (1 : ℝ)),
      elementary_cut (fun _ => 1,p.2) ha hd,fun w => ?_⟩
    by_cases hw : w ∈ Ioi a ×ˢ D <;> simp [cut,hw]
  · exact ⟨0,(sums ℱ p.2).zero_mem,fun w => by simp⟩
  · rintro x y ⟨f,hf,hx⟩ ⟨g,hg,hy⟩
    exact ⟨f+g,(sums ℱ p.2).add_mem hf hg,fun w => by simp [hx,hy,add_smul]⟩
  rintro c x ⟨f,hf,hx⟩
  exact ⟨c • f,(sums ℱ p.2).smul_mem c hf,fun w => by simp [hx,mul_smul]⟩

end FengWangKac.Ito
