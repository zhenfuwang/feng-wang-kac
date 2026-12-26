import FengWangKac.SharpGroupEmbed

/-!
# Jensen's inequality for uniform partitions
-/

noncomputable section
open Finset
namespace FengWangKac.Sharp.Ghost

variable {N n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I J : Fin n → Fin N}

def permCount (N : ℕ) := (Fintype.card (Relabel N) : ℝ)

theorem permCount_pos (N : ℕ) : 0 < permCount N := by
  unfold permCount
  positivity

omit [NormedSpace ℝ E] in
theorem norm_sum_square {ι : Type*} [Fintype ι] (f : ι → E) :
    ‖∑ i, f i‖^2 ≤ (Fintype.card ι:ℝ) * ∑ i, ‖f i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) (fun i => ‖f i‖)

theorem embed_row_bound (hd : ∀ a b, I a ≠ J b) (U : Fin N → Fin N → E) (j : Fin N) :
    ((n:ℝ)^2 * permCount N)^2 * ‖∑ i ∈ univ.erase j, U i j‖^2 ≤
      ((N:ℝ) * ↑(N-1))^2 * (permCount N * ∑ σ, ‖embedRows I J U σ j‖^2) := by
  have he := congrArg (fun x : E => ‖x‖^2) (embed_average hd U j)
  simp only [RCLike.norm_nsmul ℝ,nsmul_eq_mul,Nat.cast_mul] at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (norm_sum_square (fun σ => embedRows I J U σ j)) (sq_nonneg ((N:ℝ)*↑(N-1))))
  rw [← mul_pow ((N:ℝ)*↑(N-1)),he,← mul_pow]
  unfold permCount
  ring

def allRows (U : Fin N → Fin N → E) := ∑ j, ‖∑ i ∈ univ.erase j, U i j‖^2

def groupRows (I J : Fin n → Fin N) (U : Fin N → Fin N → E) (σ : Relabel N) :=
  ∑ b, ‖∑ a, U (σ (I a)) (σ (J b))‖^2

theorem embed_bound (hd : ∀ a b, I a ≠ J b) (hj : Function.Injective J)
    (U : Fin N → Fin N → E) :
    ((n:ℝ)^2 * permCount N)^2 * allRows U ≤
      ((N:ℝ) * ↑(N-1))^2 * (permCount N * ∑ σ, groupRows I J U σ) := by
  have h := sum_le_sum (s := univ) (fun j _ => embed_row_bound hd U j)
  simp_rw [← mul_sum] at h
  rw [sum_comm (f := fun j σ => ‖embedRows I J U σ j‖^2)] at h
  simp_rw [embed_square hj] at h
  exact h

end FengWangKac.Sharp.Ghost
