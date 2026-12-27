import FengWangKac.BoltzmannCoarseStatistic

/-! # The directed large-to-small part of the kernel -/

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

def crossPair (H : α × α → ℝ) (g : α → ℝ) (T : ℝ) (z : α × α) :=
  if g z.1 ≤ T then 0 else retained H g T z

def crossMean (μ : Measure α) (H : α × α → ℝ) (g : α → ℝ) (T : ℝ) (x : α) :=
  if g x ≤ T then 0 else projectionLow μ H g T x

def crossResidual (μ : Measure α) (H : α × α → ℝ) (g : α → ℝ) (T : ℝ) (z : α × α) :=
  crossPair H g T z - crossMean μ H g T z.1

namespace MultKernel

omit [IsProbabilityMeasure μ] in
theorem cross_meas (h : MultKernel μ g p A H) (T : ℝ) : Measurable (crossPair H g T) :=
  measurable_const.ite (measurableSet_le (h.measurable.comp measurable_fst) measurable_const)
    (h.retained_meas T)

theorem cross_residual_meas (h : MultKernel μ g p A H) (T : ℝ) :
    Measurable (crossResidual μ H g T) := by
  have hm : Measurable (crossMean μ H g T) :=
    measurable_const.ite (measurableSet_le h.measurable measurable_const) (h.low_measurable T)
  exact (h.cross_meas T).sub (hm.comp measurable_fst)

omit [IsProbabilityMeasure μ] in
theorem cross_bound (h : MultKernel μ g p A H) (T : ℝ) (x y : α) :
    |crossPair H g T (x,y)| ≤ highWeight g T x * lowWeight g T y := by
  unfold crossPair highWeight
  dsimp
  split
  · simp
  exact h.retained_bound T x y

omit [IsProbabilityMeasure μ] in
theorem cross_mean_bound (h : MultKernel μ g p A H) (hT : 0 < T) (x : α) :
    |crossMean μ H g T x| ≤ tailMean T p A * highWeight g T x := by
  unfold crossMean highWeight
  split
  · simp
  exact h.projection_bound hT x

omit [IsProbabilityMeasure μ] in
theorem residual_bound (h : MultKernel μ g p A H) (hT : 0 < T)
    (hb : tailMean T p A ≤ A) (x y : α) :
    |crossResidual μ H g T (x,y)| ≤ highWeight g T x * envelope g T A y := by
  unfold crossResidual envelope
  rw [mul_add]
  exact (abs_sub _ _).trans (add_le_add (h.cross_bound T x y)
    ((h.cross_mean_bound hT x).trans ((mul_le_mul_of_nonneg_right hb (h.high_bound T x).1).trans_eq
      (mul_comm _ _))))

theorem residual_zero (h : MultKernel μ g p A H) (T : ℝ) (x : α) :
    Integrable (fun y => crossResidual μ H g T (x,y)) μ ∧
    (∫ y, crossResidual μ H g T (x,y) ∂μ) = 0 := by
  by_cases hx : g x ≤ T
  · simp [crossResidual,crossPair,crossMean,hx]
  simp only [crossResidual,crossPair,crossMean,if_neg hx]
  refine ⟨(h.retained_row T x).sub (integrable_const _),?_⟩
  rw [integral_sub (h.retained_row T x) (integrable_const _)]
  simp [projectionLow]

end MultKernel

end FengWangKac.Boltzmann.Sums
