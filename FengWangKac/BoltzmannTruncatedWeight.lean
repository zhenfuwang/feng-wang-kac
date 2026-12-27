import FengWangKac.BoltzmannJointWeight

/-! # Splitting the multiplicative weight into small and large coordinates -/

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

def lowWeight (g : α → ℝ) (T : ℝ) (x : α) := if g x ≤ T then g x else 0
def highWeight (g : α → ℝ) (T : ℝ) (x : α) := if g x ≤ T then 0 else g x

omit [MeasurableSpace α] in
theorem split_weight (g : α → ℝ) (T : ℝ) (x : α) :
    lowWeight g T x + highWeight g T x = g x := by
  unfold lowWeight highWeight
  split <;> simp

namespace PowerWeight

omit [IsProbabilityMeasure μ] in
theorem low_meas (h : PowerWeight μ g p A) (T : ℝ) : Measurable (lowWeight g T) :=
  h.measurable.ite (measurableSet_le h.measurable measurable_const) measurable_const

omit [IsProbabilityMeasure μ] in
theorem high_meas (h : PowerWeight μ g p A) (T : ℝ) : Measurable (highWeight g T) :=
  measurable_const.ite (measurableSet_le h.measurable measurable_const) h.measurable

omit [IsProbabilityMeasure μ] in
theorem low_bound (h : PowerWeight μ g p A) (T : ℝ) (x : α) :
    0 ≤ lowWeight g T x ∧ lowWeight g T x ≤ g x := by
  unfold lowWeight
  split <;> simp [h.nonneg]

omit [IsProbabilityMeasure μ] in
theorem high_bound (h : PowerWeight μ g p A) (T : ℝ) (x : α) :
    0 ≤ highWeight g T x ∧ highWeight g T x ≤ g x := by
  unfold highWeight
  split <;> simp [h.nonneg]

omit [IsProbabilityMeasure μ] in
theorem low_sq (h : PowerWeight μ g p A) (T : ℝ) :
    Expected μ (fun x => lowWeight g T x ^ 2) A :=
  h.sq_bound.mono ((h.low_meas T).pow_const 2) (fun _ => sq_nonneg _)
    (fun x => pow_le_pow_left₀ (h.low_bound T x).1 (h.low_bound T x).2 _)

omit [IsProbabilityMeasure μ] in
theorem high_power (h : PowerWeight μ g p A) (hT : 0 < T) (x : α) :
    highWeight g T x ≤ (T ^ (p-1))⁻¹ * g x ^ p := by
  have hg := h.nonneg x
  unfold highWeight
  split
  · positivity
  next hgt =>
    rw [le_inv_mul_iff₀ (by positivity : 0 < T^(p-1))]
    have hp : 0 < g x := zero_lt_one.trans_le (h.one x)
    calc
      _ ≤ g x ^ (p-1) * g x := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hT.le (not_le.mp hgt).le (by linarith only [h.power])) hg
      _ = _ := by rw [← Real.rpow_add_one hp.ne', sub_add_cancel]

omit [IsProbabilityMeasure μ] in
theorem high_mean (h : PowerWeight μ g p A) (hT : 0 < T) :
    Expected μ (highWeight g T) ((T ^ (p-1))⁻¹ * A) :=
  (h.moment.scale (show 0 ≤ (T^(p-1))⁻¹ by positivity)).mono
    (h.high_meas T) (fun x => (h.high_bound T x).1) (h.high_power hT)

end PowerWeight

end FengWangKac.Boltzmann.Sums
