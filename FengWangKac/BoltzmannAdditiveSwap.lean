import FengWangKac.BoltzmannSignEnvelope
import FengWangKac.BoltzmannExchangePairs

/-! # Exchange comparison for kernels with an additive majorant -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def sumWeight (N : ℕ) (g : α → ℝ) (z : Copies n α) (i : Fin n) :=
  2*((N:ℝ)-1)⁻¹ * (g (z.1 i) + g (z.2 i))

def tilt (N : ℕ) (t : ℝ) := 4*t*((N:ℝ)-1)⁻¹

def tiltExp (g : α → ℝ) (b : ℝ) (x : Mask n) (X : Fin n → α) :=
  exp (b*spin x*weighted (g ∘ X) x)

theorem additive_matrix (hN : 2 ≤ N) (hg : ∀ x, 0 ≤ g x)
    (hb : ∀ x y, |H (x,y)| ≤ g x + g y) (z : Copies n α) (i j : Fin n) :
    |matrix N H z i j| ≤ sumWeight N g z i + sumWeight N g z j := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 ≤ ((N:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
  unfold matrix sumWeight
  split
  · rw [abs_mul,abs_of_nonneg hp]
    have he : |delta H z i j| ≤ 2*(g (z.1 i) + g (z.2 i)) + 2*(g (z.1 j) + g (z.2 j)) := by
      refine (abs_add_le _ _).trans ((add_le_add
        ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (hb _ _) (hb _ _))) (hb _ _))) (hb _ _)).trans ?_)
      exact le_of_eq (by ring)
    linarith only [mul_le_mul_of_nonneg_left he hp]
  rw [abs_zero]
  exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (hg _) (hg _)))
    (mul_nonneg (by positivity) (add_nonneg (hg _) (hg _)))

theorem weighted_eq (N : ℕ) (g : α → ℝ) (z : Copies n α) (x : Mask n) (t : ℝ) :
    exp (2*t*spin x*weighted (sumWeight N g z) x) =
      tiltExp g (tilt N t) x z.1 * tiltExp g (tilt N t) x z.2 := by
  unfold tiltExp weighted sumWeight tilt
  rw [← exp_add]
  congr 1
  simp only [Function.comp_apply,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem additive_swap (hN : 2 ≤ N) (hg : ∀ x, 0 ≤ g x)
    (hb : ∀ x y, |H (x,y)| ≤ g x + g y) (z : Copies n α) (ht : 0 ≤ t) :
    avg (fun x => exp (t * |doubleStat N H (Sharp.Ghost.exchange x z)|)) ≤
    2 * avg (fun x => tiltExp g (tilt N t) x z.1 * tiltExp g (tilt N t) x z.2) := by
  simp_rw [stat_swap,← weighted_eq]
  exact spin_envelope _ _ (additive_matrix hN hg hb z) ht

end FengWangKac.Boltzmann.Sums
