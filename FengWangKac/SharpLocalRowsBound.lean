import FengWangKac.SharpLocalRows

/-!
# Uniform row entropy estimate

Use the weighted binomial bound and absorb the reference probability.
The factor two converts the count of distinct pairs into m².
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m q : ℕ} {r : (Fin m → α) → ℝ} {a : α → ℝ} {b : α × α → ℝ} {U : Set α} {u A : ℝ}

def rowScale (q : ℕ) := 2 * (countScale q + 1)

theorem rowScale_pos (q : ℕ) : 0 < rowScale q :=
  mul_pos zero_lt_two (add_pos (countScale_pos q) one_pos)

theorem TwoLabels.rows_bound (h : TwoLabels μ r a b) (hl : Likelihood (law μ m) r u A)
    (hc : Real.HolderConjugate u q) (hq : 0 < q) (hU : MeasurableSet U) :
    (m:ℝ)^2 * (∫ z in U ×ˢ Set.univ, row a b z ∂μ.prod μ) ≤
      rowScale q * A * (m * μ.real U + (m * μ.real U) ^ (q:ℝ)⁻¹) := by
  let z := m * μ.real U
  have hm : (2:ℝ) ≤ m := by exact_mod_cast h.count
  have hz : 0 ≤ z := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hr : 0 ≤ ∫ z in U ×ˢ Set.univ, row a b z ∂μ.prod μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae h.zeros] with z hx
    exact lambda_nonneg (h.nb z) (h.na z.1) (fun h => hx (by rw [h,zero_mul]))
  have he := h.rows_sum hl (Real.holderConjugate_iff.mp hc).1 hU
  have hc' := hl.log_count hc (zero_lt_two.trans_le h.count) hq hU
  have h₀ : z ≤ A * (z + z ^ (q:ℝ)⁻¹) :=
    (le_add_of_nonneg_right (Real.rpow_nonneg hz _)).trans
      (le_mul_of_one_le_left (by positivity) hl.one)
  have h₁ : (m:ℝ)^2 ≤ 2 * m * ((m:ℝ)-1) := by nlinarith
  unfold rowScale
  dsimp only [z] at h₀
  linarith only [he,hc',h₀,mul_le_mul_of_nonneg_right h₁ hr]

end FengWangKac.Sharp
