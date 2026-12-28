import FengWangKac.ItoFourthModulus

/-! # Fourth power bounds from single-time marginals -/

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

variable [IsFiniteMeasure Q]
omit [NormedSpace ℝ E] [SecondCountableTopology E]

theorem FourthEnergy.of_slices (hm : Measurable u) (hk : 0 ≤ B)
    (hi : ∀ r : ℝ, 0 < r → Integrable (fun x => ‖u (r,x)‖^4) Q ∧
      (∫ x, ‖u (r,x)‖^4 ∂Q) ≤ B) : FourthEnergy Q u := by
  refine ⟨B,hk,?_⟩
  intro s t hs hst
  have he : Measurable (fun w => ‖u w‖^4) := hm.norm.pow_const 4
  have hI : Integrable (fun w => ‖u w‖^4) (window Q s t) := by
    refine (integrable_prod_iff he.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (hi r (hs.trans_lt hr.1)).1
    have hj := he.norm.stronglyMeasurable.integral_prod_right' (ν := Q)
    refine (integrable_const B).mono' hj.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [Real.norm_eq_abs, abs_pow, abs_norm]
    exact (hi r (hs.trans_lt hr.1)).2
  exact ⟨hI,window_upper hst hI fun r hr => (hi r (hs.trans_lt hr.1)).2⟩

theorem FourthEnergy.finite (hf : FourthEnergy Q u) (hm : Measurable u) : FiniteEnergy Q u := by
  obtain ⟨_,_,hb⟩ := hf
  refine ⟨hm,fun T ht => ((integrable_const 1).add (hb le_rfl ht).1).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards with w
  change ‖‖u w‖^2‖ ≤ 1 + ‖u w‖^4
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (‖u w‖^2-1)]

end FengWangKac.Ito
