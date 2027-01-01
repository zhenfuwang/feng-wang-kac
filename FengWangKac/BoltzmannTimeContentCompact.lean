import FengWangKac.BoltzmannTimeContentSupport

/-! # A one-dimensional covering lemma with prescribed scales and prices -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal Topology

namespace FengWangKac.Boltzmann.Continuation.Viscosity
namespace TimeContent

variable {E : Set ℝ} {P R W : ℕ → ℝ} {a b x y s t r d ε : ℝ}
variable {F : Finset (ℕ × ℝ)} {n i : ℕ}

/-- The cumulative minimum cost gives a dual measure. If every such measure
vanishes on the set, finite covers have arbitrarily small total cost. -/
theorem Data.cheap (h : Data E R P)
    (hn : ∀ μ : Measure ℝ, IsFiniteMeasure μ →
      (∀ i : ℕ, ∀ t : ℝ, μ.real (Ico t (t+R i)) ≤ P i) → μ E = 0)
    (hε : 0 < ε) : ∃ F, Covers E R F ∧ (∑ z ∈ F, P z.1) < ε := by
  obtain ⟨x,hx⟩ := h.compact.bddAbove
  have he := hn _ h.finite h.stieltjes_bound
  have ht : h.mono.stieltjesFunction.measure univ = 0 := by
    rw [← union_compl_self E]
    exact measure_union_null he h.support
  rw [StieltjesFunction.measure_univ _ h.left (h.right hx),
    sub_zero,ENNReal.ofReal_eq_zero] at ht
  obtain ⟨_,⟨F,hF,rfl⟩,hP⟩ := exists_lt_of_csInf_lt (h.nonempty x) (ht.trans_lt hε)
  exact ⟨F,fun y hy => hF y ⟨hy,hx hy⟩,hP⟩

end TimeContent
end FengWangKac.Boltzmann.Continuation.Viscosity
