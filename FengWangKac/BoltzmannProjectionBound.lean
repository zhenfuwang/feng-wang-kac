import FengWangKac.BoltzmannRestrictedRows

/-! # Bounds on both projections using the complementary tail -/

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

def smallMean (μ : Measure α) (H : α × α → ℝ) (g : α → ℝ) (T : ℝ) (x : α) :=
  if g x ≤ T then projectionLow μ H g T x else 0

def grandMean (μ : Measure α) (H : α × α → ℝ) (g : α → ℝ) (T : ℝ) :=
  ∫ x, smallMean μ H g T x ∂μ

def tailMean (T p A : ℝ) := (T^(p-1))⁻¹*A

theorem tailMean_pos (hT : 0 < T) (hA : 0 < A) (p : ℝ) : 0 < tailMean T p A := by
  unfold tailMean; positivity

namespace MultKernel

theorem small_meas (h : MultKernel μ g p A H) (T : ℝ) :
    Measurable (smallMean μ H g T) :=
  (h.low_measurable T).ite (measurableSet_le h.measurable measurable_const) measurable_const

theorem small_integrable (h : MultKernel μ g p A H) (T : ℝ) :
    Integrable (smallMean μ H g T) μ :=
  (h.low_integrable T).indicator (measurableSet_le h.measurable measurable_const)

omit [IsProbabilityMeasure μ] in
theorem projection_bound (h : MultKernel μ g p A H) (hT : 0 < T) (x : α) :
    |projectionLow μ H g T x| ≤ tailMean T p A * g x := by
  have hv := (h.high_mean hT).scale (h.nonneg x)
  have hz := (h.row_integrable x).sub (h.retained_row T x)
  have he : (∫ y, H (x,y) - retained H g T (x,y) ∂μ) = -projectionLow μ H g T x := by
    rw [integral_sub (h.row_integrable x) (h.retained_row T x),h.all_rows,zero_sub]
    rfl
  rw [← abs_neg,← he,mul_comm]
  exact abs_integral_le_integral_abs.trans ((integral_mono hz.abs hv.integrable
    (h.discarded_bound T x)).trans hv.le)

omit [IsProbabilityMeasure μ] in
theorem small_bound (h : MultKernel μ g p A H) (hT : 0 < T) (x : α) :
    |smallMean μ H g T x| ≤ tailMean T p A * lowWeight g T x := by
  unfold smallMean lowWeight
  split
  · exact h.projection_bound hT x
  simp

theorem grand_bound (h : MultKernel μ g p A H) (hT : 0 < T) :
    |grandMean μ H g T| ≤ tailMean T p A ^ 2 := by
  have ha := zero_lt_one.trans_le h.bound_one
  have hv := (h.high_mean hT).scale (tailMean_pos hT ha p).le
  have hz := (h.low_integrable T).sub (h.small_integrable T)
  have he : (∫ x, projectionLow μ H g T x - smallMean μ H g T x ∂μ) =
      -grandMean μ H g T := by
    rw [integral_sub (h.low_integrable T) (h.small_integrable T),h.low_zero,zero_sub]
    rfl
  rw [← abs_neg,← he,sq]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono hz.abs hv.integrable (fun x => ?_)).trans hv.le)
  change |projectionLow μ H g T x - smallMean μ H g T x| ≤ tailMean T p A * highWeight g T x
  unfold smallMean highWeight
  split
  · simp
  rw [sub_zero]
  exact h.projection_bound hT x

end MultKernel

end FengWangKac.Boltzmann.Sums
