import FengWangKac.ItoPastPoint

/-! # Stepwise approximation of a process by predictable past samples -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
open KacProcess.Grid
variable {n k : ℕ}

theorem predictable_cell (ha : 0 ≤ a) (hab : a ≤ b) (hd : MeasurableSet[ℱ a] D) :
    MeasurableSet[predictable ℱ] (Ioc a b ×ˢ D) := by
  have he : Ioc a b ×ˢ D = (Ioi a ×ˢ D) \ (Ioi b ×ˢ D) := by
    ext w
    exact ⟨fun hw => ⟨⟨hw.1.1,hw.2⟩,fun h => (not_lt.mpr hw.1.2) h.1⟩,
      fun hw => ⟨⟨hw.1.1,le_of_not_gt fun h => hw.2 ⟨h,hw.1.2⟩⟩,hw.1.2⟩⟩
  rw [he]
  exact (ray ha hd).diff (ray (ha.trans hab) (ℱ.mono hab _ hd))

variable {E : Type*} [Zero E] [MeasurableSpace E] {X : ℝ → Ω → E}

def pastSample (X : ℝ → Ω → E) (n : ℕ) (w : ℝ × Ω) : E :=
  if 0 < w.1 then X (point n (previous n w.1)) w.2 else 0

theorem pastSample_measurable (h : ∀ t, 0 ≤ t → Measurable[ℱ t] (X t)) (n : ℕ) :
    Measurable[predictable ℱ] (pastSample X n) := by
  classical
  intro A ha
  let B := Ioi (0 : ℝ) ×ˢ (univ : Set Ω)
  have hb : MeasurableSet[predictable ℱ] B := ray le_rfl MeasurableSet.univ
  have he : pastSample X n ⁻¹' A =
      (if (0 : E) ∈ A then Bᶜ else ∅) ∪
        ⋃ k, Ioc (point n k) (point n (k+1)) ×ˢ (X (point n k) ⁻¹' A) := by
    ext w
    rw [mem_union,mem_iUnion,mem_preimage]
    constructor
    · intro hw
      by_cases ht : 0 < w.1
      · right
        exact ⟨_,previous_cell n ht,by simpa [pastSample,ht] using hw⟩
      left
      have hx : (0 : E) ∈ A := by simpa [pastSample,ht] using hw
      simp [hx,B,ht]
    rintro (hw|⟨k,hk,hw⟩)
    · split at hw
      · have ht : ¬0 < w.1 := fun h => hw ⟨h,mem_univ _⟩
        rw [pastSample,if_neg ht]
        assumption
      exact False.elim hw
    have ht := (point_nonneg n k).trans_lt hk.1
    simpa [pastSample,ht,previous_eq hk] using hw
  rw [he]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun k =>
    predictable_cell (point_nonneg n k) ((point_mono n).monotone (Nat.le_succ k))
      (h _ (point_nonneg n k) ha))
  split
  · exact hb.compl
  exact @MeasurableSet.empty _ (predictable ℱ)

end FengWangKac.Ito
