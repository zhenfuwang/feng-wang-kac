import FengWangKac.BoltzmannSignDomination
import FengWangKac.BoltzmannSignQuadratic

/-! # Comparison with a quadratic form whose coefficients split as a sum -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}

def spin (x : Mask n) := ∑ i, sign i x
def weighted (u : Fin n → ℝ) (x : Mask n) := ∑ i, u i * sign i x

theorem abs_spin (x : Mask n) : |spin x| ≤ n := by
  have h (i : Fin n) : |sign i x| = 1 := by
    rcases (char_sign i).values x with he|he <;> simp [he]
  exact (abs_sum_le_sum_abs _ _).trans (by simp [h])

theorem split_spin (t : ℝ) (u : Fin n → ℝ) (x : Mask n) :
    (∑ i, ∑ j, t*(u i+u j)*(sign i x * sign j x)) =
    2*t*spin x*weighted u x := by
  have he (i j : Fin n) : t*(u i+u j)*(sign i x * sign j x) =
      t*(u i*sign i x)*sign j x + t*sign i x*(u j*sign j x) := by ring
  simp only [he,sum_add_distrib,← mul_sum,← sum_mul,spin,weighted]
  ring

theorem spin_comparison (M : Fin n → Fin n → ℝ) (u : Fin n → ℝ)
    (hb : ∀ i j, |M i j| ≤ u i + u j) (t : ℝ) :
    avg (fun x => exp (t * bilinear M x x)) ≤
      avg (fun x => exp (2*|t| *spin x*weighted u x)) := by
  have h := sign_domination (univ : Finset (Fin n × Fin n))
    (fun e => t * M e.1 e.2) (fun e => |t| *(u e.1+u e.2))
    (fun e x => sign e.1 x * sign e.2 x)
    (fun e => (char_sign e.1).mul (char_sign e.2))
    (fun e => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _))
  simp only [Fintype.sum_prod_type,split_spin] at h
  simpa only [bilinear,mul_sum,mul_assoc] using h

theorem spin_envelope (M : Fin n → Fin n → ℝ) (u : Fin n → ℝ)
    (hb : ∀ i j, |M i j| ≤ u i + u j) (ht : 0 ≤ t) :
    avg (fun x => exp (t * |bilinear M x x|)) ≤
      2 * avg (fun x => exp (2*t*spin x*weighted u x)) := by
  refine (avg_mono (fun x => exp_abs_bound (bilinear M x x) t)).trans ?_
  rw [avg_add,two_mul]
  simpa only [abs_neg,abs_of_nonneg ht] using
    add_le_add (spin_comparison M u hb t) (spin_comparison M u hb (-t))

end FengWangKac.Boltzmann.Sums
