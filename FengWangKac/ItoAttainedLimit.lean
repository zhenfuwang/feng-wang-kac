import FengWangKac.ItoAttained

/-! # Stability under locally dominated convergence of stochastic integrands -/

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

variable [IsFiniteMeasure Q] {F : ℕ → ℝ × Ω → E}

theorem MaxFamily.limit (h : MaxFamily Q ℱ S) (hf : ∀ n, Attained S (F n))
    (hu : FiniteEnergy Q u)
    (he : ∀ T, 0 ≤ T → Tendsto (fun n => ∫ w, ‖F n w - u w‖^2 ∂window Q 0 T) atTop (𝓝 0)) :
    Attained S u := by
  apply h.attained hu
  intro T ht ε hε
  obtain ⟨n,hn⟩ := ((he T ht).eventually (gt_mem_nhds hε)).exists
  obtain ⟨M,hm⟩ := hf n
  exact ⟨(F n,M),hm,hn.le⟩

theorem MaxFamily.dominated (h : MaxFamily Q ℱ S) (hf : ∀ n, Attained S (F n))
    (hu : FiniteEnergy Q u) (he : ∀ w, Tendsto (fun n => F n w) atTop (𝓝 (u w)))
    {g : ℝ × Ω → ℝ} (hg : Local Q g) (hb : ∀ n w, ‖F n w - u w‖^2 ≤ g w) :
    Attained S u := by
  refine h.limit hf hu (fun T ht => ?_)
  conv_rhs => rw [← integral_zero (α := ℝ × Ω) (G := ℝ) (μ := window Q 0 T)]
  refine tendsto_integral_of_dominated_convergence (F := fun n w => ‖F n w - u w‖ ^ 2) g
    (fun n => ((((hf n).finite h.1).sub hu).integrable T ht).aestronglyMeasurable)
    (hg T ht) ?_ ?_
  · intro n
    filter_upwards with w
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb n w
  filter_upwards with w
  simpa using ((he w).sub_const (u w)).norm.pow 2

end FengWangKac.Ito
