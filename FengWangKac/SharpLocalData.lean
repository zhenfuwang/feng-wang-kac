import FengWangKac.SharpLocalRowsBound
import FengWangKac.SharpPairBound
import FengWangKac.SharpPairTail
import FengWangKac.SharpRosenthalCorrelation

/-!
# Simultaneous verification of the pair information estimates

The three constants used for row tests, exceptional labels, and centered
correlations depend only on the even integer moment order.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m n : ℕ} {r : (Fin m → α) → ℝ} {a : α → ℝ} {b : α × α → ℝ} {u A : ℝ}

def labelScale (n : ℕ) := tailFactor (2*n) + rowScale (2*n) + 2 * pairScale n

theorem labelScale_ge (n : ℕ) : 1 ≤ labelScale n := by
  unfold labelScale
  linarith only [tailFactor_ge (2*n),rowScale_pos (2*n),pairScale_pos n]

theorem TwoLabels.data (h : TwoLabels μ r a b) (hl : Likelihood (law μ m) r u A)
    (hc : Real.HolderConjugate u (↑(2*n):ℝ)) (hn : 0 < n)
    (hd : m * (∫ x, a x * log (a x) ∂μ) ≤ A) :
    Data μ a b m (labelScale n * A) (↑(2*n):ℝ)⁻¹ := by
  have hA := zero_le_one.trans hl.one
  have hB : A ≤ labelScale n * A := le_mul_of_one_le_left hA (labelScale_ge n)
  have hq : 0 < 2*n := by omega
  have hq' : (2:ℝ) ≤ ↑(2*n) := by exact_mod_cast (show 2 ≤ 2*n by omega)
  have hm : 0 < (m:ℝ) := by exact_mod_cast zero_lt_two.trans_le h.count
  rw [← h.one_info.2] at hd
  obtain ⟨hi,ht⟩ := tail_estimate h.toLabelTests hl hc h.count hq h.ma h.na h.nb h.one_info.1 hd
  have ht₀ := tailFactor_ge (2*n)
  have hr := rowScale_pos (2*n)
  have hp := pairScale_pos n
  refine ⟨hm,hl.one.trans hB,⟨by positivity,?_⟩,h.ma,h.mb,h.na,h.nb,h.symm,h.zeros,
    h.int_a,h.int_b,h.pair_info.1,h.row_integrable,h.one_info.1,hd.trans hB,?_,hi,?_,?_⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le zero_lt_two hq'
  · intro U hU
    refine (h.rows_bound hl hc hq hU).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ hA) ?_)
    · unfold labelScale
      linarith
    · have hμ : 0 ≤ μ.real U := measureReal_nonneg
      positivity
  · refine ht.trans (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans ht₀) hA)
      (mul_le_mul_of_nonneg_right ?_ hA) 4)
    unfold labelScale
    linarith
  · intro K hK H hH hs hb hv
    refine (hl.correlation h.toLabelTests hc hn h.count K hK H hH hs hb hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hA) ?_)
    · unfold labelScale
      linarith
    · have hu : 0 ≤ testSize μ m H :=
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
      positivity

end FengWangKac.Sharp
