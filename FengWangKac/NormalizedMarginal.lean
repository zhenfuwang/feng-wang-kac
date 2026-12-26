import FengWangKac.ConditionalCost

/-!
# Exact entropy per particle under marginalization

For an exchangeable law, conditioning on the first coordinate reduces
the estimate for a block of size k+1 to the estimate for size k. The
one-particle bound follows from disjoint blocks, with no rounding loss.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ExchangeableDensity

variable {n k : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}

theorem block_entropy (h : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hk : 0 < k) (hkn : k ≤ n) :
    n * totalEntropy (marginalDensity hkn F) (tensorDensity f) ≤
      k * totalEntropy F (tensorDensity f) := by
  induction k, hk using Nat.le_induction generalizing n with
  | base => simpa only [Nat.cast_one,one_mul] using h.one_block hF hf hkn
  | succ k hk ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hkn' : k ≤ n := Nat.le_of_succ_le_succ hkn
      let e : Fin k ⊕ Fin (n-k) ≃ Fin n :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn'))
      have hc := h.compare_cost hF hf e (by
        intro G hG hp
        rw [hG.left_entropy e hkn']
        exact ih hG hp hkn')
      dsimp only at hc
      rw [h.left_entropy (extend e) hkn, h.left_entropy (lead n) (Nat.succ_pos _)] at hc
      have hs := h.one_block hF hf (Nat.succ_pos _)
      rw [Nat.cast_succ] at hs
      rw [Nat.cast_succ,Nat.cast_succ]
      exact combine_blocks (by exact_mod_cast (show 0 < n by omega))
        (by exact_mod_cast hkn') hc hs

/-- The normalized marginal estimate used at the end of Section 3. -/
theorem normalized_marginal (h : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hk : 0 < k) (hkn : k ≤ n) :
    normalizedEntropy (marginalDensity hkn F) (tensorDensity f) ≤
      normalizedEntropy F (tensorDensity f) := by
  have hn := hk.trans_le hkn
  have hb := h.block_entropy hF hf hk hkn
  rw [totalEntropy_eq hk,totalEntropy_eq hn,mul_left_comm (k:ℝ)] at hb
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast hk : (0:ℝ) < k)).mp
    ((mul_le_mul_iff_right₀ (by exact_mod_cast hn : (0:ℝ) < n)).mp hb)

theorem sharp_pinsker (h : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hk : 0 < k) (hkn : k ≤ n) :
    (∫ x, |marginalDensity hkn F x - tensorDensity f x|) ≤
      √(2 * k * normalizedEntropy F (tensorDensity f)) :=
  ((hF.marginal hf hkn).pinsker hk).trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (h.normalized_marginal hF hf hk hkn) (by positivity)))

end FengWangKac.ExchangeableDensity
