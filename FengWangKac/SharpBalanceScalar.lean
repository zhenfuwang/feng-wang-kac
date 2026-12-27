import FengWangKac.SharpBalanceReference

/-! # The scalar inequality for the five terms of the first marginal balance -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}


def combined (C U V J E : ℝ) := |C|+|U|+|V|+|J|+|E|

theorem combined_nonneg (C U V J E : ℝ) : 0 ≤ combined C U V J E := by
  unfold combined
  positivity

private theorem scaled_error {x y C : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : |y| ≤ C) : -x*y ≤ C :=
  (le_abs_self _).trans (by rw [abs_mul,abs_neg,abs_of_nonneg hx]
                            exact (mul_le_of_le_one_left (abs_nonneg y) hx').trans hy)

theorem scalar_rate {n x a L R W Z F T j e C U V J E : ℝ}
    (hn : 0 < n) (hx : 1/2 ≤ x) (hx' : x ≤ 1) (ha : 0 < a)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (hw : 0 ≤ W)
    (hz : |Z| ≤ C * (1+W) * (L+1/n^2))
    (hf : a/2*L^2 - U*R*L ≤ F) (ht : |T| ≤ V*R*L)
    (hj : |j| ≤ J*L) (he : |e| ≤ E/n*L) :
    -x * (Z/n + F + T) + j/n + e ≤
      -(a/4)*L^2 + combined C U V J E * R * L +
      combined C U V J E / n * (1+W) * (L+1/n^2) := by
  have hx₀ : 0 ≤ x := by linarith
  have hd : L ≤ (1+W)*(L+1/n^2) :=
    (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hw))
  have hz' := div_le_div_of_nonneg_right ((scaled_error hx₀ hx' hz).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity)) (by positivity))) hn.le
  have ht' := (scaled_error hx₀ hx' ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self V) hr) hl)
  have hj' := div_le_div_of_nonneg_right (((le_abs_self _).trans hj).trans
    (mul_le_mul (le_abs_self _) hd hl (abs_nonneg _))) hn.le
  have he' := ((le_abs_self _).trans he).trans (mul_le_mul
    (div_le_div_of_nonneg_right (le_abs_self E) hn.le) hd hl (by positivity))
  have hu : x*U ≤ |U| := (le_abs_self _).trans (by
    rw [abs_mul,abs_of_nonneg hx₀]
    exact mul_le_of_le_one_left (abs_nonneg _) hx')
  have hf' : -x * F ≤ -(a/4)*L^2 + |U| * R*L := by
    have h₁ := mul_le_mul_of_nonneg_left hf hx₀
    have h₂ := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ a*L^2)
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hr) hl
    linarith only [h₁,h₂,h₃]
  have h₁ : |U| + |V| ≤ combined C U V J E := by
    unfold combined; linarith [abs_nonneg C,abs_nonneg J,abs_nonneg E]
  have h₂ : |C| + |J| + |E| ≤ combined C U V J E := by
    unfold combined; linarith [abs_nonneg U,abs_nonneg V]
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hr) hl
  have h₄ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ hn.le)
    (by positivity : 0 ≤ (1+W)*(L+1/n^2))
  simp only [div_eq_mul_inv] at hz' hj' he' hf' h₄ ⊢
  linarith only [hz',ht',hj',he',hf',h₃,h₄]

end FengWangKac.Sharp.Balance
