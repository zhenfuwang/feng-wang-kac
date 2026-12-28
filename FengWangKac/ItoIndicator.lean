import FengWangKac.ItoApproxClosure

/-! # Indicator fields and approximation of the entire time axis -/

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

variable {A B : Set (ℝ × Ω)}

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem FiniteEnergy.indicator (hu : FiniteEnergy Q u) (ha : MeasurableSet A) :
    FiniteEnergy Q (A.indicator u) := by
  have he : energy (A.indicator u) = A.indicator (energy u) := by
    funext w
    by_cases hw : w ∈ A <;> simp [hw,energy]
  refine ⟨hu.measurable.indicator ha,?_⟩
  rw [he]
  exact fun T ht => (hu.integrable T ht).indicator ha

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedSpace ℝ E] mΩ in
theorem indicator_diff (A B : Set (ℝ × Ω)) (u : ℝ × Ω → E) (w : ℝ × Ω) :
    ‖A.indicator u w - B.indicator u w‖^2 ≤ energy u w := by
  by_cases ha : w ∈ A <;> by_cases hb : w ∈ B <;> simp [ha,hb,energy]

omit [BorelSpace E] [SecondCountableTopology E] in

theorem MaxFamily.whole (h : MaxFamily Q ℱ S) (hp : p ∈ S) :
    Approximable Q (elementary ℱ p) p.1 := by
  refine ⟨(h.sound hp).field,?_⟩
  intro T _ ε hε
  have he : (Ito.cut 0 Set.univ p).1 =ᵐ[window Q 0 T] p.1 := by
    filter_upwards [window_time Q 0 T] with w hw using cut_field_on p (mem_univ w.2) hw.1
  exact ⟨_,elementary_cut p le_rfl MeasurableSet.univ,(error_eq_zero he).trans_le hε.le⟩

end FengWangKac.Ito
