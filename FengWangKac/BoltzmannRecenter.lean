import FengWangKac.BoltzmannProjectionBound

/-! # Restoring cancellation on the retained square -/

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

def smallPair (H : α × α → ℝ) (g : α → ℝ) (T : ℝ) (z : α × α) :=
  if g z.1 ≤ T then retained H g T z else 0

def restored (μ : Measure α) (H : α × α → ℝ) (g : α → ℝ) (T : ℝ) (z : α × α) :=
  smallPair H g T z - smallMean μ H g T z.1 - smallMean μ H g T z.2 + grandMean μ H g T

namespace MultKernel

omit [IsProbabilityMeasure μ] in
theorem smallPair_meas (h : MultKernel μ g p A H) (T : ℝ) : Measurable (smallPair H g T) :=
  (h.retained_meas T).ite (measurableSet_le (h.measurable.comp measurable_fst) measurable_const)
    measurable_const

omit [IsProbabilityMeasure μ] in
theorem smallPair_bound (h : MultKernel μ g p A H) (T : ℝ) (x y : α) :
    |smallPair H g T (x,y)| ≤ lowWeight g T x * lowWeight g T y := by
  unfold smallPair lowWeight
  dsimp
  by_cases hx : g x ≤ T
  · rw [if_pos hx,if_pos hx]
    exact h.retained_bound T x y
  simp [hx]

omit [IsProbabilityMeasure μ] in
theorem smallPair_row (h : MultKernel μ g p A H) (T : ℝ) (x : α) :
    Integrable (fun y => smallPair H g T (x,y)) μ ∧
      (∫ y, smallPair H g T (x,y) ∂μ) = smallMean μ H g T x := by
  by_cases hx : g x ≤ T
  · simp only [smallPair,smallMean,if_pos hx]
    exact ⟨h.retained_row T x,rfl⟩
  simp [smallPair,smallMean,hx]

theorem restored_centered (h : MultKernel μ g p A H) (T : ℝ) :
    Centered μ (restored μ H g T) where
  measurable := by
    have hm := h.small_meas T
    have hv := h.smallPair_meas T
    unfold restored
    fun_prop
  symmetry x y := by
    have he : smallPair H g T (x,y) = smallPair H g T (y,x) := by
      by_cases hx : g x ≤ T <;> by_cases hy : g y ≤ T <;>
        simp [smallPair,retained,hx,hy,h.center.symmetry x y]
    unfold restored
    rw [he]
    ring
  row := by
    refine ae_of_all _ fun x => ?_
    obtain ⟨hi,he⟩ := h.smallPair_row T x
    have hu : Integrable (fun y => smallPair H g T (x,y) - smallMean μ H g T x) μ :=
      hi.sub (integrable_const (smallMean μ H g T x))
    have hv := h.small_integrable T
    have hw : Integrable (fun y => smallPair H g T (x,y) - smallMean μ H g T x -
        smallMean μ H g T y) μ := hu.sub hv
    simp only [restored]
    rw [integral_add hw (integrable_const _),integral_sub hu hv,
      integral_sub hi (integrable_const _),he]
    simp [grandMean]

theorem restored_bound (h : MultKernel μ g p A H) (hT : 0 < T)
    (hb : tailMean T p A ≤ A) : ProductBound (restored μ H g T) (envelope g T A) := by
  intro x y
  have hm (x) := (h.small_bound hT x).trans (mul_le_mul_of_nonneg_right hb (h.low_bound T x).1)
  have hh := (h.grand_bound hT).trans
    (pow_le_pow_left₀ (tailMean_pos hT (zero_lt_one.trans_le h.bound_one) p).le hb 2)
  unfold restored envelope
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (h.smallPair_bound T x y) (hm x))) (hm y))) hh).trans_eq ?_)
  ring

end MultKernel

end FengWangKac.Boltzmann.Sums
