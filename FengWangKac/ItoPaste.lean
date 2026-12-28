import FengWangKac.ItoCutProcess

/-! # Pasting a new evolution on one branch of a past event -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

theorem Balance.paste [IsFiniteMeasure Q] {X : ℝ → Ω → ℂ} {d : ℝ × Ω → ℂ}
    (h : Balance Q ℱ Y v) (g : Balance Q ℱ Z u)
    (ho : Observable ℱ X) (hi : Local Q d)
    (ha : 0 ≤ a) (hd : MeasurableSet[ℱ a] D) (hg : Weight ℱ a G)
    (pre : ∀ r, r ≤ a → ∀ x, X r x = Y r x)
    (pre' : ∀ r, r ≤ a → ∀ x, d (r,x) = v (r,x))
    (off : ∀ r, ∀ x ∉ D, X r x = Y r x)
    (off' : ∀ r, ∀ x ∉ D, d (r,x) = v (r,x))
    (post : ∀ r, a ≤ r → ∀ x ∈ D, X r x = G x * Z r x)
    (post' : ∀ r, a < r → ∀ x ∈ D, d (r,x) = G x * u (r,x)) :
    Balance Q ℱ X d := by
  apply balance_of_split ho hi
  · intro s t hs hst ht H hh
    refine (h.step hs hst hh).transfer ?_ ?_ hst
    · intro r hr x
      rw [pre r (hr.2.trans ht)]
    intro r hr x
    rw [pre' r (hr.2.trans ht)]
  intro s t hsa hst H hh
  have hm := ℱ.mono hsa _ hd
  have hs := ha.trans hsa
  refine Step.split ?_ ?_ hs hst hh hm ho hi
  · have h₁ := (hh.indicator hm).mul (hg.later hsa)
    refine (g.step hs hst h₁).transfer ?_ ?_ hst
    · intro r hr x
      by_cases hx : x ∈ D
      · rw [post r (hsa.trans hr.1) x hx,mul_assoc]
      simp [hx]
    intro r hr x
    by_cases hx : x ∈ D
    · rw [post' r (hsa.trans_lt hr.1) x hx,mul_assoc]
    simp [hx]
  refine (h.step hs hst (hh.indicator hm.compl)).transfer ?_ ?_ hst
  · intro r _ x
    by_cases hx : x ∈ D
    · simp [hx]
    rw [off r x hx]
  intro r _ x
  by_cases hx : x ∈ D
  · simp [hx]
  rw [off' r x hx]

end FengWangKac.Ito
