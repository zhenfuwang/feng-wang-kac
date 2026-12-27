import FengWangKac.BoltzmannExchangePairs

/-! # Control of the squared coefficients by the four pooled arrays -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def poolEntry (H : α × α → ℝ) (z : Copies n α) (i j : Fin n) :=
  H (z.1 i,z.1 j)^2 + H (z.1 i,z.2 j)^2 + H (z.2 i,z.1 j)^2 + H (z.2 i,z.2 j)^2

def pool (H : α × α → ℝ) (z : Copies n α) :=
  ∑ i, ∑ j, if i ≠ j then poolEntry H z i j else 0

theorem delta_sq (H : α × α → ℝ) (z : Copies n α) (i j : Fin n) :
    delta H z i j ^ 2 ≤ 4 * poolEntry H z i j := by
  suffices ∀ a b c d : ℝ, (a-b-c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) from this _ _ _ _
  intro a b c d
  nlinarith only [sq_nonneg (a-b+c-d),sq_nonneg (a+b),sq_nonneg (c+d)]

theorem matrix_sq (z : Copies n α) (N : ℕ) :
    squareSum (matrix N H z) ≤ (((N:ℝ)-1)⁻¹)^2 * (4*pool H z) := by
  simp only [squareSum,pool,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases hij : i < j
  · rw [matrix,if_pos hij,if_pos hij.ne,mul_pow]
    exact mul_le_mul_of_nonneg_left (delta_sq H z i j) (sq_nonneg _)
  rw [matrix,if_neg hij,zero_pow (by decide : 2 ≠ 0)]
  unfold poolEntry
  split <;> positivity

theorem normalization_square (hN : 2 ≤ N) :
    (((N:ℝ)-1)⁻¹)^2 * (N:ℝ)^2 ≤ 4 := by
  have hh : (2:ℝ) ≤ N := by exact_mod_cast hN
  rw [inv_pow,inv_mul_le_iff₀ (pow_pos (by linarith : 0 < (N:ℝ)-1) 2)]
  nlinarith only [hh,sq_nonneg ((N:ℝ)-2)]

theorem pool_swap (z : Copies n α) (hN : 2 ≤ N) (hA : 0 ≤ A)
    (hp : pool H z ≤ A*N^2) (ht : 512*t^2*A ≤ 1) :
    avg (fun x => exp (t * |doubleStat N H (Sharp.Ghost.exchange x z)|)) ≤ 2 * exp (1/2) := by
  have hh : squareSum (matrix N H z) ≤ 16*A := by
    refine (matrix_sq z N).trans ?_
    calc
      _ ≤ (((N:ℝ)-1)⁻¹)^2 * (4*(A*N^2)) := by gcongr
      _ = 4*A*((((N:ℝ)-1)⁻¹)^2 * (N:ℝ)^2) := by ring
      _ ≤ 4*A*4 := by gcongr; exact normalization_square hN
      _ = 16*A := by ring
  simp_rw [stat_swap]
  refine sign_absolute _ (fun i => by simp [matrix]) ?_
  linarith only [ht,mul_le_mul_of_nonneg_left hh (sq_nonneg t)]

end FengWangKac.Boltzmann.Sums
