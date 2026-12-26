import FengWangKac.HigherBernsteinContraction

/-!
# Reaction terms for Lemma 2.8

One factor always supplies the extra inverse power of the bracket.
When both derivatives are below the top order, the exponents add to m.
-/

noncomputable section
open Real

namespace FengWangKac.HigherBernstein
open Higher Bernstein

def constant (A B G P : ℝ) := 9 * A * (1 + G + P) + 8 * π * ((1 + P^2) * B)

variable {m : ℕ} {A B G P c : ℝ} {f : Velocity → ℝ} {σ : Velocity → DiffusionFrame}

theorem constant_pos (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ G) (hp : 0 < P) :
    0 < constant A B G P := by unfold constant; positivity

namespace Bounds

variable (h : Bounds m A B G P c f σ)

include h

theorem reaction_bound {J I : Word} (hp : 0 < J.length)
    (hl : J.length + I.length = m) (v : Velocity) :
    |partialD J f v * partialD I f v| ≤
      (1 + P^2) * B * scale m c (σ v) f v := by
  have hv := bracket_pos v
  have hf := h.pos v
  have hb := h.b_pos
  have hP := h.p_pos
  obtain ⟨_,hx,hf'⟩ := h.scale_parts v
  rw [abs_mul]
  by_cases hj : J.length = m
  · have hi : I = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hi, nil, abs_of_pos hf]
    calc
      _ ≤ √(orderedSquare m f v) * f v := mul_le_mul_of_nonneg_right (word_le hj _ _) hf.le
      _ = f v * bracket v * (√(orderedSquare m f v) / bracket v) := by field_simp
      _ ≤ _ := mul_le_mul ((h.weight v).trans
          (le_mul_of_one_le_left hb.le (le_add_of_nonneg_right (sq_nonneg _)))) hx
        (by positivity) (by positivity)
  · have he : bracket v ^ J.length * bracket v ^ I.length =
        bracket v * bracket v ^ (m-1) := by
      rw [← pow_add, ← pow_succ',hl, Nat.sub_add_cancel (by omega)]
    calc
      _ ≤ P * bracket v ^ J.length * f v * (P * bracket v ^ I.length * f v) :=
        mul_le_mul (h.prior_word (by omega) v) (h.prior_word (by omega) v)
          (abs_nonneg _) (by positivity)
      _ = P^2 * (f v * bracket v) * (bracket v ^ (m-1) * f v) := by
        linear_combination P^2 * f v ^ 2 * he
      _ ≤ _ := mul_le_mul
        (mul_le_mul (le_add_of_nonneg_left zero_le_one) (h.weight v)
          (by positivity) (by positivity)) hf' (by positivity) (by positivity)

theorem term_bound {p : Split} (hp : 0 < p.1.length)
    (hl : p.1.length + p.2.length = m) (v : Velocity) :
    |term (entries σ) f p v| ≤ constant A B G P * scale m c (σ v) f v := by
  unfold term constant
  rw [add_mul, mul_assoc (8 * π)]
  apply (abs_add_le _ _).trans
  refine add_le_add (h.contraction_bound hp hl v) ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < 8 * π)]
  exact mul_le_mul_of_nonneg_left (h.reaction_bound hp hl v) (by positivity)

end Bounds
end FengWangKac.HigherBernstein
