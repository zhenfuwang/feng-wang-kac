import FengWangKac.RotationBasic

/-!
# Algebra of the angular logarithmic comparison

The correction term is a total angular derivative. After summing, the
mixed term contains only the traces of the two angular Hessians. The
trace bound uses the three rotation fields and requires no symmetry of
the ordered derivatives.
-/

noncomputable section
open Finset

namespace FengWangKac.Rotation.LogComparison

theorem cell {g b c d A B U V W : ℝ}
    (h₁ : g * d = 2 * c) (h₂ : g * A = 2 * B - b * d)
    (h₃ : V = 2 * W - c * d) :
    8 * B ^ 2 = 2 * (g * A) ^ 2 +
      4 * ((U * c + b * B) * d + b * c * A) - 4 * U * (2 * W - V) := by
  have h : 2 * b * c * A = b * d * (2 * B - b * d) := by
    rw [← h₂,show 2 * b * c * A = b * (2*c) * A by ring,← h₁]
    ring
  rw [h₂,h₃]
  linarith only [h]

private theorem trace_bound (A : Fin 3 → Fin 3 → ℝ) :
    (∑ i, A i i)^2 ≤ 3 * ∑ i, ∑ j, (A i j)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => A i i) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at h
  rw [mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right
    (sum_le_sum fun i _ => single_le_sum (f := fun j => (A i j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)) (by norm_num))

theorem compare (A B D : Fin 3 → Fin 3 → ℝ)
    (hc : ∀ i j, 8 * (B i j) ^ 2 =
      2 * (A i j) ^ 2 + 4 * D i j - 4 * B i i * (2 * B j j - A j j)) :
    8 * (∑ i, ∑ j, (B i j) ^ 2) ≤
      5 * (∑ i, ∑ j, (A i j) ^ 2) + 4 * (∑ i, ∑ j, D i j) := by
  have h := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => hc i j
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul] at h
  linarith only [h,trace_bound A,sq_nonneg ((∑ i, A i i) - 2 * (∑ i, B i i)),
    sq_nonneg (∑ i, B i i)]

end FengWangKac.Rotation.LogComparison
