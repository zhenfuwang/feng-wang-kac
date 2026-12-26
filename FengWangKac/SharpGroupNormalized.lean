import FengWangKac.SharpGroupPartition

/-!
# Centered rows with the empirical normalization
-/

noncomputable section
open Finset
namespace FengWangKac.Sharp.Ghost

variable {N n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I J : Fin n → Fin N}

def normalized (U : Fin N → Fin N → E) :=
  allRows U / (↑(N-1) : ℝ)^2

omit [NormedSpace ℝ E] in
theorem normalized_nonneg (U : Fin N → Fin N → E) : 0 ≤ normalized U :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem normalized_bound (hN : 2 ≤ N) (hn : N ≤ 4*n)
    (hd : ∀ a b, I a ≠ J b) (hj : Function.Injective J)
    (U : Fin N → Fin N → E) :
    ((n:ℝ)^2 * permCount N) * normalized U ≤ 16 * ∑ σ, groupRows I J U σ := by
  have hn' : 0 < n := by omega
  have hN' : 0 < N-1 := by omega
  have hp := permCount_pos N
  have ht : (N:ℝ)^2 ≤ 16 * (n:ℝ)^2 := by
    have h : (N:ℝ) ≤ 4*n := by exact_mod_cast hn
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans_eq (by ring)
  have hs : 0 ≤ ∑ σ, groupRows I J U σ :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  unfold normalized
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 * permCount N by positivity)
  rw [← mul_assoc,← sq]
  refine (embed_bound hd hj U).trans ?_
  rw [mul_pow (N:ℝ)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
    (mul_nonneg hp.le hs)).trans_eq (by ring)

theorem normalized_eq (U : Fin N → Fin N → E) :
    normalized U = ∑ j, ‖(↑(N-1):ℝ)⁻¹ • ∑ i ∈ univ.erase j, U i j‖^2 := by
  rw [normalized,allRows,sum_div]
  exact sum_congr rfl fun j _ => by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,mul_comm,div_eq_mul_inv]

end FengWangKac.Sharp.Ghost
