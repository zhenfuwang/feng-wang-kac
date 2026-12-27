import FengWangKac.SharpEntropyComparison

/-!
# A short-time estimate for the total entropy

Keeping the initial localization cost and subtracting the Gronwall
shift gives a bound that vanishes as time tends to zero and the
particle count tends to infinity.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

private theorem early_exp {C T : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ T) (hT : T ≤ 1) :
    exp (C*T) - 1 ≤ exp C * (C*T) := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(C*T))) (exp_pos (C*T)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at he
  exact le_trans (by linarith only [he] : exp (C*T)-1 ≤ exp (C*T) * (C*T))
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_of_le_one_right hC hT))
        (mul_nonneg hC ht))

theorem early_entropy_comparison {N : ℕ} {T A C : ℝ} {y g : ℝ → ℝ}
    (hN : 0 < N) (hT : 0 ≤ T) (ht : T ≤ 1) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hinit : y 0 ≤ 2 / N * exp (-2 * (N : ℝ)))
    (hint : IntervalIntegrable g volume 0 T)
    (he : ∀ t ∈ Icc 0 T, y t ≤ y 0 + ∫ r in (0 : ℝ)..t, g r)
    (hg : ∀ᵐ r ∂volume.restrict (Ioc 0 T), g r ≤ C * (y r + 1 / N)) :
    N * (y T + A * exp (-2 * (N : ℝ))) ≤
      (exp C * C + 2 * exp C + A) * (T + 1 / N) := by
  have hn : 0 < (N : ℝ) := by positivity
  have hy : y T + 1 / N ≤ (2 / N * exp (-2 * (N : ℝ)) + 1 / N) * exp (C*T) := by
    refine integral_gronwall (y := fun t => y t + 1 / N) hT hC hint
      (fun t ht => add_nonneg (hpos t ht) (by positivity)) ?_ hg
    intro t ht
    linarith only [hinit,he t ht]
  have hsmall : exp (-2 * (N : ℝ)) ≤ 1/N := by
    rw [neg_mul,exp_neg,one_div]
    exact inv_anti₀ hn (by linarith [add_one_le_exp (2 * N)])
  have htail : N * exp (-2 * (N : ℝ)) ≤ 1/N := by
    rw [show -2*(N:ℝ) = -(N:ℝ) + -(N:ℝ) by ring,exp_add,exp_neg]
    have hi : (exp (N:ℝ))⁻¹ ≤ 1/N := by
      rw [one_div]
      exact inv_anti₀ hn (by linarith [add_one_le_exp (N:ℝ)])
    exact (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) hi) hn.le).trans_eq
      (by field_simp)
  have hb := mul_le_mul hsmall (exp_le_exp.mpr (mul_le_of_le_one_right hC ht))
    (exp_pos _).le (by positivity)
  have he' := mul_le_mul_of_nonneg_left hy hn.le
  have he'' : (N:ℝ) * y T + 1 ≤ (2*exp (-2 * (N:ℝ))+1)*exp (C*T) := by
    convert he' using 1 <;> field_simp
  linarith only [he'',hb,mul_le_mul_of_nonneg_left htail hA,early_exp hC hT ht,
    show 0 ≤ exp C * C * (1/N) by positivity,
    show 0 ≤ 2 * exp C * T by positivity,show 0 ≤ A * T by positivity]

end FengWangKac.Sharp.Lower
