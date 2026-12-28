import FengWangKac.ItoSpacetimeLimit

/-! # Pointwise convergence with a common integrable energy bound -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}

variable {F : ℕ → ℝ × Ω → E}

theorem Fast.control (h : Fast Q F u) (hf : ∀ n, FiniteEnergy Q (F n))
    (hu : FiniteEnergy Q u) (ht : 0 ≤ t) :
    ∃ g : ℝ × Ω → ℝ, Integrable g (window Q 0 t) ∧ ∀ᵐ w ∂window Q 0 t,
      Tendsto (fun n => F n w) atTop (𝓝 (u w)) ∧ ∀ n, energy (F n) w ≤ g w := by
  obtain ⟨C,_,hb⟩ := h
  let d := fun n w => ‖F n w - u w‖ ^ 2
  have hi (n : ℕ) : Integrable (d n) (window Q 0 t) :=
    ((hf n).sub hu).integrable t ht
  have hp (n : ℕ) (w) : 0 ≤ d n w := sq_nonneg _
  have hs : Summable (fun n => ∫ w, d n w ∂window Q 0 t) :=
    speed_summable (fun n => integral_nonneg (hp n)) (hb t ht)
  obtain ⟨g,hg,he⟩ := summable_control hi hp hs
  refine ⟨_,(hg.add (hu.integrable t ht)).const_mul 2,?_⟩
  filter_upwards [he] with w hw
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hw.1.tendsto_atTop_zero.eventually (gt_mem_nhds (pow_pos hε 2))] with n hn
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hn
  intro n
  have hq := square_triangle (F n w) (u w) 0
  rw [sub_zero,zero_sub,norm_neg] at hq
  exact hq.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hw.2 n) _) zero_le_two)

end FengWangKac.Ito
