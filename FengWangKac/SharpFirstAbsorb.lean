import FengWangKac.SharpFirstComparison

/-! # Absorbing the first-marginal flux errors -/

noncomputable section
open Real
namespace FengWangKac.Sharp.First

def growth (c B : ℝ) := B^2 / c + 2*B

theorem growth_nonneg {c B : ℝ} (hc : 0 < c) (hb : 0 ≤ B) : 0 ≤ growth c B := by
  unfold growth
  positivity

private theorem absorb_aux {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    2 * u * v ≤ c * v^2 + u^2 / c := by
  rw [← sub_le_iff_le_add',le_div_iff₀ hc]
  nlinarith only [sq_nonneg (u-c*v)]

theorem absorb {E D L c B N : ℝ} (hc : 0 < c) (hb : 0 ≤ B)
    (hn : 1 ≤ N) (he : 0 ≤ E) (hd : 0 ≤ D) :
    -c * L^2 + B * √E * L + B/N * (1 + √D) * (L + 1/N^2) ≤
      growth c B * E + growth c B / N^2 * (1 + D) := by
  have hn' := zero_lt_one.trans_le hn
  have h₁ := absorb_aux hc (B * √E) L
  rw [mul_pow,Real.sq_sqrt he] at h₁
  have h₂ := absorb_aux hc (B/N * (1 + √D)) L
  have ha : (1 + √D)^2 ≤ 2 * (1 + D) := by
    nlinarith only [Real.sq_sqrt hd,sq_nonneg (1-√D)]
  have h₃ : (B/N * (1 + √D))^2 / c ≤ 2 * (B^2/c) / N^2 * (1+D) := by
    rw [mul_pow]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sq_nonneg (B/N))) hc.le).trans_eq ?_
    ring
  have h₄ : B/N * (1 + √D) * (1/N^2) ≤ 2*B / N^2 * (1+D) := by
    have h : 1 + √D ≤ 2 * (1 + D) := by
      nlinarith only [ha,Real.sqrt_nonneg D]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (div_le_self hb hn) h
      (by positivity) hb) (by positivity : 0 ≤ 1/N^2)).trans_eq ?_
    ring
  unfold growth
  have h₅ : 0 ≤ B^2/c * E := by positivity
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ h₅ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,mul_nonneg hb he]

end FengWangKac.Sharp.First
