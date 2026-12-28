import FengWangKac.ItoExhaustion

/-! # Local identification with integrals on initial sublevel events -/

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

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedSpace ℝ E] mΩ in
theorem cut_congr (he : ∀ x ∈ D, ∀ t, p.1 (t,x) = q.1 (t,x) ∧ p.2 t x = q.2 t x) :
    cut 0 D p = cut 0 D q := by
  apply Prod.ext
  · funext ⟨t,x⟩
    by_cases hx : x ∈ D
    · by_cases ht : 0 < t
      · rw [cut_field_on p hx ht,cut_field_on q hx ht,(he x hx t).1]
      rw [cut_field_off p (.inl (le_of_not_gt ht)),cut_field_off q (.inl (le_of_not_gt ht))]
    rw [cut_field_off p (.inr hx),cut_field_off q (.inr hx)]
  funext t x
  by_cases hx : x ∈ D
  · rcases le_total 0 t with ht|ht
    · rw [cut_process_on p hx ht,cut_process_on q hx ht,(he x hx t).2,(he x hx 0).2]
    rw [cut_before D p ht,cut_before D q ht]
  rw [cut_process_off 0 t p hx,cut_process_off 0 t q hx]

theorem MaxFamily.localize [IsFiniteMeasure Q] (h : MaxFamily Q ℱ S)
    (hu : FiniteEnergy Q p.1) (hm : Process ℱ p.2) {A : ℕ → Set Ω}
    (ha : ∀ n, MeasurableSet[ℱ 0] (A n)) (he : ∀ x, ∀ᶠ n in atTop, x ∈ A n)
    (hl : ∀ n, ∃ q ∈ S, ∀ x ∈ A n, ∀ t, p.1 (t,x) = q.1 (t,x) ∧ p.2 t x = q.2 t x) :
    p ∈ S := by
  apply h.of_cuts hu hm he
  intro n
  obtain ⟨q,hq,hc⟩ := hl n
  rw [cut_congr hc]
  exact h.cut hq le_rfl (ha n)

end FengWangKac.Ito
