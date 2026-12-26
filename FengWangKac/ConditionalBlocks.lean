import FengWangKac.ConditionalSymmetry

/-! # Entropy of the one-particle marginal and changes of block coordinates -/

noncomputable section
open MeasureTheory

namespace FengWangKac.ExchangeableDensity

variable {n k r : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}

theorem left_entropy (h : ExchangeableDensity F) (e : Fin k ⊕ Fin r ≃ Fin n)
    (hk : k ≤ n) (f : Velocity → ℝ) :
    totalEntropy (leftMarginal (F ∘ joinBlocks e)) (tensorDensity f) =
    totalEntropy (marginalDensity hk F) (tensorDensity f) := by
  have hs := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin] at hs
  have hr : r = n-k := by omega
  subst r
  have he := h.left_eq e (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk)))
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp only [entropyDensity,marginalDensity,hx]

theorem one_block (h : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hn : 1 ≤ n) :
    n * totalEntropy (marginalDensity hn F) (tensorDensity f) ≤ totalEntropy F (tensorDensity f) :=
  common_marginal_entropy_bound hf (hF.marginal hf hn).integrable_left hF
    (h.all_marginals hF hf hn) n (by simp)

theorem combine_blocks {n k x y z : ℝ} (hn : 0 < n) (hk : k ≤ n)
    (h : n * (x - y) ≤ k * (z - y)) (h₁ : (n+1) * y ≤ z) :
    (n+1)*x ≤ (k+1)*z := by
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ n+1),
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hk)]

end FengWangKac.ExchangeableDensity
