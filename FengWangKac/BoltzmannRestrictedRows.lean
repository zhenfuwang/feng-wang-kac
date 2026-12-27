import FengWangKac.BoltzmannEveryRow

/-! # Integrating only the small second coordinate of a centered kernel -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}
variable {ν : Measure (Fin n → α)} [IsProbabilityMeasure ν]
variable {U V W : (Fin n → α) → ℝ} {I : Finset (Fin n)}
variable {T R L K : ℝ}
open InformationTheory

def retained (H : α × α → ℝ) (g : α → ℝ) (T : ℝ) (z : α × α) :=
  if g z.2 ≤ T then H z else 0

def projectionLow (μ : Measure α) (H : α × α → ℝ) (g : α → ℝ) (T : ℝ) (x : α) :=
  ∫ y, retained H g T (x,y) ∂μ

namespace MultKernel

omit [IsProbabilityMeasure μ] in
theorem retained_meas (h : MultKernel μ g p A H) (T : ℝ) : Measurable (retained H g T) :=
  h.center.measurable.ite (measurableSet_le (h.measurable.comp measurable_snd)
    measurable_const) measurable_const

omit [IsProbabilityMeasure μ] in
theorem retained_bound (h : MultKernel μ g p A H) (T : ℝ) (x y : α) :
    |retained H g T (x,y)| ≤ g x * lowWeight g T y := by
  unfold retained lowWeight
  dsimp
  split
  · exact h.major x y
  simp

omit [IsProbabilityMeasure μ] in
theorem discarded_bound (h : MultKernel μ g p A H) (T : ℝ) (x y : α) :
    |H (x,y) - retained H g T (x,y)| ≤ g x * highWeight g T y := by
  unfold retained highWeight
  dsimp
  split
  · simp
  rw [sub_zero]
  exact h.major x y

omit [IsProbabilityMeasure μ] in
theorem row_integrable (h : MultKernel μ g p A H) (x : α) :
    Integrable (fun y => H (x,y)) μ :=
  (h.bound.integrable.const_mul (g x)).mono'
    (h.center.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (h.major x y))

omit [IsProbabilityMeasure μ] in
theorem retained_row (h : MultKernel μ g p A H) (T : ℝ) (x : α) :
    Integrable (fun y => retained H g T (x,y)) μ :=
  (h.row_integrable x).indicator (measurableSet_le h.measurable measurable_const)

omit [IsProbabilityMeasure μ] in
theorem retained_finite (h : MultKernel μ g p A H) (T : ℝ) :
    Integrable (retained H g T) (μ.prod μ) := by
  have hi := h.bound.integrable.mul_prod h.bound.integrable
  refine hi.mono' (h.retained_meas T).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (h.retained_bound T z.1 z.2).trans
    (mul_le_mul_of_nonneg_left (h.low_bound T _).2 (h.nonneg _))

theorem low_measurable (h : MultKernel μ g p A H) (T : ℝ) :
    Measurable (projectionLow μ H g T) :=
  (h.retained_meas T).stronglyMeasurable.integral_prod_right'.measurable

theorem low_integrable (h : MultKernel μ g p A H) (T : ℝ) :
    Integrable (projectionLow μ H g T) μ := (h.retained_finite T).integral_prod_left

theorem low_zero (h : MultKernel μ g p A H) (T : ℝ) :
    (∫ x, projectionLow μ H g T x ∂μ) = 0 := by
  unfold projectionLow
  rw [← integral_prod _ (h.retained_finite T),integral_prod_symm _ (h.retained_finite T)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  unfold retained
  by_cases hy : g y ≤ T
  · simp only [if_pos hy]
    simp_rw [fun x => h.center.symmetry x y]
    exact h.all_rows y
  simp [hy]

end MultKernel

end FengWangKac.Boltzmann.Sums
