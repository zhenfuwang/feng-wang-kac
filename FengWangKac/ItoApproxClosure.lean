import FengWangKac.ItoApproxLinear

/-! # Mean-square and dominated closure of elementary approximation -/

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

namespace Approximable

variable {F : ℕ → ℝ × Ω → E}

theorem limit (h : Family Q ℱ S) (hf : ∀ n, Approximable Q S (F n))
    (hu : FiniteEnergy Q u) (he : ∀ T, 0 ≤ T → Tendsto
      (fun n => error Q T u (F n)) atTop (𝓝 0)) :
    Approximable Q S u := by
  refine ⟨hu,?_⟩
  intro T ht ε hε
  obtain ⟨n,hn⟩ := ((he T ht).eventually (gt_mem_nhds (by positivity : 0 < ε/4))).exists
  obtain ⟨p,hp,he⟩ := (hf n).approx T ht (ε/4) (by positivity)
  refine ⟨p,hp,(error_triangle (h hp).field hu (hf n).finite ht).trans ?_⟩
  change error Q T p.1 (F n) ≤ _ at he
  linarith only [he,hn]

theorem dominated (h : Family Q ℱ S) (hf : ∀ n, Approximable Q S (F n))
    (hu : FiniteEnergy Q u) (he : ∀ w, Tendsto (fun n => F n w) atTop (𝓝 (u w)))
    {g : ℝ × Ω → ℝ} (hg : Local Q g) (hb : ∀ n w, ‖u w - F n w‖^2 ≤ g w) :
    Approximable Q S u := by
  refine limit h hf hu (fun T ht => ?_)
  conv_rhs => rw [← integral_zero (α := ℝ × Ω) (G := ℝ) (μ := window Q 0 T)]
  refine tendsto_integral_of_dominated_convergence
    (F := fun n w => ‖u w - F n w‖ ^ 2) g
    (fun n => ((hu.sub (hf n).finite).integrable T ht).aestronglyMeasurable)
    (hg T ht) ?_ ?_
  · intro n
    filter_upwards with w
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb n w
  filter_upwards with w
  simpa using ((tendsto_const_nhds (x := u w)).sub (he w)).norm.pow 2

end Approximable

end FengWangKac.Ito
