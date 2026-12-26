import FengWangKac.SharpSmoothGhostSigns

/-!
# An even-moment Khintchine estimate for Hilbert-valued sums

The constant depends only on the moment order. The proof inducts
on the exponent and then adds one summand at a time.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.Ghost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def signConstant : ℕ → ℝ
  | 0 => 1
  | r+1 => Rosenthal.jump (r+1) * (signConstant r + 1)

theorem signConstant_pos (r : ℕ) : 0 < signConstant r := by
  induction r with
  | zero => exact one_pos
  | succ r ih => rw [signConstant]; exact mul_pos (Rosenthal.jump_pos _) (by positivity)

def count (n : ℕ) : ℝ := Fintype.card (Mask n)

theorem count_pos (n : ℕ) : 0 < count n := by
  unfold count
  exact_mod_cast Fintype.card_pos (α := Mask n)

private theorem moment_step {w v X Y d : ℝ} {r : ℕ} (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (hx : X ≤ d * signConstant (r+1) * w^(r+1))
    (hy : Y ≤ d * signConstant r * w^r) :
    X + Rosenthal.jump (r+1) * (Y * v + d * v^(r+1)) ≤
      d * signConstant (r+1) * (v+w)^(r+1) := by
  have hc := signConstant_pos r
  have hj := Rosenthal.jump_pos (r+1)
  have h₁ := pow_le_pow_left₀ hw (le_add_of_nonneg_left hv) r
  have h₂ := pow_le_pow_left₀ hv (le_add_of_nonneg_right hw) r
  have h₃ := hy.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h₄ := mul_le_mul_of_nonneg_right h₃ hv
  have h₅ := mul_le_mul_of_nonneg_right h₂ hv
  have h₆ := mul_le_mul_of_nonneg_right h₁ hw
  rw [signConstant] at hx ⊢
  simp only [pow_succ] at hx ⊢
  linarith only [hx,mul_le_mul_of_nonneg_left h₄ hj.le,
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ d * Rosenthal.jump (r+1) by positivity),
    mul_le_mul_of_nonneg_left h₆
      (show 0 ≤ d * Rosenthal.jump (r+1) * (signConstant r+1) by positivity)]

theorem sign_moment (u : Fin n → E) (r : ℕ) (I : Finset (Fin n)) :
    (∑ s, (‖partialSum u I s‖^2)^r) ≤
      count n * signConstant r * (∑ i ∈ I, ‖u i‖^2)^r := by
  induction r generalizing I with
  | zero => simp [count,signConstant]
  | succ r ih =>
    induction I using Finset.induction_on with
    | empty => simp [partialSum]
    | @insert i I hi hind =>
      rw [sum_insert hi]
      have ht (s : Mask n) := norm_step (partialSum u I s) (term u i s) r
      have he (s : Mask n) : partialSum u (insert i I) s = term u i s + partialSum u I s :=
        sum_insert hi
      simp_rw [he]
      refine (sum_le_sum (s := univ) fun s _ => ht s).trans ?_
      simp only [norm_term,sum_add_distrib,← mul_sum,← sum_mul,
        sum_const,card_univ,nsmul_eq_mul]
      have hz := cancel u hi r
      simp only [mul_assoc (2 * (r+1:ℝ)),← mul_sum,hz,mul_zero,add_zero]
      exact moment_step (sum_nonneg fun i _ => sq_nonneg ‖u i‖) (sq_nonneg ‖u i‖)
        (count_pos n).le hind (ih I)

end FengWangKac.Sharp.Ghost
