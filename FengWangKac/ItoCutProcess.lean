import FengWangKac.ItoCutEnergy

/-! # Adaptation of the selected post-event increments -/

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

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem Process.cut (h : Process ℱ p.2) (ha : 0 ≤ a) (hd : MeasurableSet[ℱ a] D) :
    Process ℱ (Ito.cut a D p).2 := by
  refine ⟨?_,?_,fun x => by rw [cut_before D p ha]; rfl⟩
  · have he : Function.uncurry (Ito.cut a D p).2 =
        (Ioi a ×ˢ D).indicator (fun w => p.2 w.1 w.2 - p.2 a w.2) := by
      funext w
      by_cases hr : a < w.1 <;> by_cases hx : w.2 ∈ D <;>
        simp [Function.uncurry,Ito.cut,hr,hx]
    rw [he]
    exact (h.joint.sub ((h.measurable a).comp measurable_snd)).indicator
      (measurableSet_Ioi.prod (ℱ.le a _ hd))
  intro t ht
  rcases le_total t a with hta|hat
  · rw [cut_before D p hta]
    exact measurable_const
  rcases hat.eq_or_lt with rfl|hl
  · rw [cut_before D p le_rfl]
    exact measurable_const
  simp only [Ito.cut,if_pos hl]
  exact ((h.adapted t ht).sub ((h.adapted a ha).mono (ℱ.mono hl.le) le_rfl)).indicator
    (ℱ.mono hl.le _ hd)

end FengWangKac.Ito
