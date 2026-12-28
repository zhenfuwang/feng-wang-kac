import FengWangKac.ItoProcess

/-! # Locally square integrable fields on the time half-line -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}

def energy (u : ℝ × Ω → E) (w : ℝ × Ω) : ℝ := ‖u w‖ ^ 2

structure FiniteEnergy (Q : Measure Ω) (u : ℝ × Ω → E) : Prop where
  measurable : Measurable u
  integrable : Local Q (energy u)

namespace FiniteEnergy

theorem zero (Q : Measure Ω) (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] :
    FiniteEnergy Q (0 : ℝ × Ω → E) := by
  refine ⟨measurable_const,?_⟩
  intro T _
  unfold energy
  simp

omit [NormedSpace ℝ E] in
theorem add (hu : FiniteEnergy Q u) (hv : FiniteEnergy Q v) : FiniteEnergy Q (u + v) := by
  refine ⟨hu.measurable.add hv.measurable,fun T ht => ?_⟩
  have hi := ((hu.integrable T ht).add (hv.integrable T ht)).const_mul 2
  refine hi.mono' ((hu.measurable.add hv.measurable).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with w
  simp only [energy,Pi.add_apply,Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u w) (v w)) 2).trans ?_
  nlinarith [sq_nonneg (‖u w‖ - ‖v w‖)]

theorem smul (hu : FiniteEnergy Q u) (c : ℝ) : FiniteEnergy Q (c • u) := by
  refine ⟨measurable_const.smul hu.measurable,?_⟩
  intro T ht
  unfold energy
  simp only [Pi.smul_apply,norm_smul,mul_pow]
  exact (hu.integrable T ht).const_mul _

theorem sub (hu : FiniteEnergy Q u) (hv : FiniteEnergy Q v) : FiniteEnergy Q (u - v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hu.add (hv.smul (-1))

end FiniteEnergy

end FengWangKac.Ito
