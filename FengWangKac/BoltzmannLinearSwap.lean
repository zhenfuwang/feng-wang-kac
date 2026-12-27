import FengWangKac.BoltzmannLinearVariance

/-! # The sign estimate for the difference of two linear statistics -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def difference (g : α → ℝ) (z : Copies n α) := single g z.1 - single g z.2

theorem difference_swap (g : α → ℝ) (z : Copies n α) (x : Mask n) :
    difference g (exchange x z) = ∑ i, sign i x * (g (z.1 i) - g (z.2 i)) := by
  rw [difference,single,single,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : i ∈ x <;> simp [sign,exchange,mix,h]

theorem difference_square (g : α → ℝ) (z : Copies n α)
    (h₁ : ∑ i, g (z.1 i)^2 ≤ A) (h₂ : ∑ i, g (z.2 i)^2 ≤ A) :
    ∑ i, (g (z.1 i) - g (z.2 i))^2 ≤ 4*A := by
  refine (sum_le_sum (g := fun i => 2 * (g (z.1 i)^2 + g (z.2 i)^2))
    (fun i _ => by nlinarith only [sq_nonneg (g (z.1 i) + g (z.2 i))])).trans ?_
  rw [← mul_sum,sum_add_distrib]
  linarith only [h₁,h₂]

theorem linear_swap (g : α → ℝ) (z : Copies n α)
    (h₁ : ∑ i, g (z.1 i)^2 ≤ A) (h₂ : ∑ i, g (z.2 i)^2 ≤ A)
    (ht : 0 ≤ t) (he : 32*t*A ≤ 1) :
    avg (fun x => exp (2*t * difference g (exchange x z)^2)) ≤ exp (1/2) := by
  have hh := mul_le_mul_of_nonneg_left (difference_square g z h₁ h₂) ht
  have hb : 4*(2*t)*(∑ i, (g (z.1 i) - g (z.2 i))^2) ≤ 1 := by linarith only [hh,he]
  simp_rw [difference_swap]
  refine (sign_square_sum (fun i => g (z.1 i) - g (z.2 i)) univ (by positivity) hb).trans ?_
  exact exp_le_exp.mpr (by linarith only [hb])

theorem linear_close {x y : ℝ} (ht : 0 ≤ t) (he : 32*t*A ≤ 1) (hy : y^2 ≤ 4*A) :
    exp (t*x^2) ≤ exp 1 * exp (2*t*(x-y)^2) := by
  rw [← exp_add,exp_le_exp]
  have hx : x^2 ≤ 2*(x-y)^2 + 2*y^2 := by nlinarith [sq_nonneg (x-2*y)]
  linarith only [mul_le_mul_of_nonneg_left hx ht,mul_le_mul_of_nonneg_left hy ht,he]

end FengWangKac.Boltzmann.Sums
