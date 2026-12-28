import FengWangKac.ItoFrequency
import FengWangKac.KacDiagonalFatou

/-! # The zero-frequency limit of the integrated quadratic rate -/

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
omit [BorelSpace E] [SecondCountableTopology E]

omit [IsFiniteMeasure Q] in
theorem oscillatory_limit (hm : Process ℱ M) {d : ℝ × Ω → ℝ}
    (hi : Integrable d (window Q 0 t)) :
    Tendsto (fun n => ∫ w, Real.cos (2 * frequency n * M w.1 w.2) * d w ∂window Q 0 t)
      atTop (𝓝 (∫ w, d w ∂window Q 0 t)) := by
  refine tendsto_integral_of_dominated_convergence (fun w => ‖d w‖) ?_ hi.norm ?_ ?_
  · intro n
    exact ((measurable_const.mul hm.joint).cos.aestronglyMeasurable).mul hi.aestronglyMeasurable
  · intro n
    filter_upwards with w
    rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  filter_upwards with w
  have hu := ((Real.continuous_cos.tendsto _).comp
    ((frequency_zero.const_mul 2).mul_const (M w.1 w.2))).mul_const (d w)
  simpa [Function.comp_def] using hu

theorem Family.sine_limit (h : Family Q ℱ S) (hp : p ∈ S) (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ x, sineSq (frequency n) (p.2 t x) ∂Q) atTop
      (𝓝 (∫ w, energy p.1 w ∂window Q 0 t)) :=
  (oscillatory_limit (h hp).process ((h hp).field.integrable t ht)).congr
    (fun n => (h.frequency_eq hp ht (frequency_pos n)).symm)

end FengWangKac.Ito
