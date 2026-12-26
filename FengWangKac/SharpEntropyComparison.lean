import FengWangKac.FiniteTime

/-!
# Entropy comparison with inverse particle number error

Shift by exactly 1/N before applying the integral form of Gronwall's
inequality. The same proof includes one particle.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.Sharp

theorem entropy_comparison {N : ℕ} {T A C : ℝ} {y g : ℝ → ℝ}
    (hN : 0 < N) (hT : 0 ≤ T) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hinit : y 0 ≤ 2 / N * exp (-2 * (N : ℝ)))
    (hint : IntervalIntegrable g volume 0 T)
    (he : ∀ t ∈ Icc 0 T, y t ≤ y 0 + ∫ r in (0 : ℝ)..t, g r)
    (hg : ∀ᵐ r ∂volume.restrict (Ioc 0 T), g r ≤ C * (y r + 1 / N)) :
    y T + A * exp (-2 * (N : ℝ)) ≤ (3+A) / N * exp (C * T) := by
  have hn : 0 < (N : ℝ) := by positivity
  have ho : (0 : ℝ) ≤ 1 / N := by positivity
  have h₀ : y 0 ≤ 2 / N := hinit.trans (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (by linarith)))
  have hy : y T + 1 / N ≤ 3 / N * exp (C * T) := by
    refine integral_gronwall (y := fun t => y t + 1 / N) hT hC hint
      (fun t ht => add_nonneg (hpos t ht) ho) ?_ hg
    intro t ht
    linarith only [h₀, he t ht, show (3:ℝ) / N = 2 / N + 1 / N by ring]
  have ht : A * exp (-2 * (N : ℝ)) ≤ A / N := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hA hn (by linarith [add_one_le_exp (2 * N)])
  rw [add_div, add_mul]
  exact add_le_add ((le_add_of_nonneg_right ho).trans hy)
    (ht.trans (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))))

end FengWangKac.Sharp
