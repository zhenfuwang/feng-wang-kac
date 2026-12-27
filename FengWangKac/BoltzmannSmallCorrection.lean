import FengWangKac.BoltzmannRecenter
import FengWangKac.BoltzmannConditionalLinear
import FengWangKac.BoltzmannTruncationCost

/-! # The linear projection term left after restoring cancellation -/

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

def smallLinear (μ : Measure α) (H : α × α → ℝ) (g : α → ℝ) (T p A : ℝ)
    (_x : Fin n → α) (y : α) :=
  (smallMean μ H g T y - grandMean μ H g T) / tailMean T p A

theorem tailMean_level (hp : 2 < p) (hA : 0 < A) (hn : 0 < n) :
    let b := tailMean (powerLevel n p) p A
    0 < b ∧ b ≤ A ∧ n*b^2 = A^2 := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr hh
  refine ⟨tailMean_pos (powerLevel_pos hn p) hA _,?_,?_⟩
  · rw [tailMean,powerLevel_rate hp]
    exact mul_le_of_le_one_left hA.le (inv_le_one_of_one_le₀ he)
  rw [tailMean,powerLevel_rate hp,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    ← mul_assoc,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul]

theorem MultKernel.small_linear (h : MultKernel μ g p A H) (hT : 0 < T)
    (hb : tailMean T p A ≤ A) (n : ℕ) :
    ConditionalRow μ g T A (univ : Finset (Fin n)) (smallLinear μ H g T p A) where
  measurable := ((h.small_meas T).comp measurable_snd |>.sub measurable_const).div_const _
  fixed _ _ := rfl
  zero x := by
    unfold smallLinear
    rw [integral_div,integral_sub (h.small_integrable T) (integrable_const _)]
    simp [grandMean]
  bound x y := by
    have hp := tailMean_pos hT (zero_lt_one.trans_le h.bound_one) p
    rw [smallLinear,abs_div,abs_of_pos hp,div_le_iff₀ hp,envelope]
    have hm := h.grand_bound hT
    linarith only [abs_sub (smallMean μ H g T y) (grandMean μ H g T),
      h.small_bound hT y,hm,mul_le_mul_of_nonneg_left hb hp.le]

def smallScore (μ : Measure α) (H : α × α → ℝ) (g : α → ℝ) (T p A : ℝ) (X : Fin n → α) :=
  rowScore univ (smallLinear μ H g T p A) X

theorem smallScore_nonneg (μ : Measure α) (H : α × α → ℝ) (g : α → ℝ) (T p A : ℝ)
    (X : Fin n → α) : 0 ≤ smallScore μ H g T p A X :=
  rowScore_nonneg _ _ _

end FengWangKac.Boltzmann.Sums
