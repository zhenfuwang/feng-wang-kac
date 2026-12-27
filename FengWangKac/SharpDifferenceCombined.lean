import FengWangKac.SharpDifferenceMajorant

/-! # The cost of the combined majorant in terms of the unweighted score integral -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}
variable {N D : ℝ}

def majorCost (c Q C D F : ℝ) (q : ℕ) :=
  2 * (2 * (F + (18*C^2)^2 * tailRoot c Q) +
    D^2 * (2 * ((2*C)^2 * Q + localCost q * (diskMass * F))))

theorem majorCost_nonneg {F : ℝ} (hQ : 0 ≤ Q) (hF : 0 ≤ F) (c C D : ℝ) (q : ℕ) :
    0 ≤ majorCost c Q C D F q := by
  have ht := tailRoot_nonneg c Q
  have hm := diskMass_nonneg
  have hl := localCost_nonneg q
  unfold majorCost
  positivity

theorem inverse_bound {A M Y : ℝ} (hm : 0 ≤ M) (hy : 1 / N^4 ≤ Y) :
    (A/N^2)^2 * M ≤ A^2*M*Y := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hy
    (mul_nonneg (sq_nonneg A) hm))
  rw [div_pow,← pow_mul]
  ring

theorem major_energy {F Y : ℝ} (a : Scale q N h X C) (b : Control s φ q h X C)
    (ht : Tail s c Q) (hc : 0 < c) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hu : Energy s (fun z => ‖φ z‖) (F*Y)) (hy : 1 / N^4 ≤ Y) :
    Energy s (majorant s φ q (radius h X) N C D)
      ((radius h X)⁻¹^2 * (majorCost c Q C D F q * Y)) := by
  have hC := a.c_pos
  have hr := a.r_pos
  have hm := b.density.continuous.measurable
  have hp := fun z => (b.pos z).le
  have hi := (thin_energy ht hc b.density b.pos N C).mono
    (inverse_bound (tailRoot_nonneg c Q) hy)
  have hj := (constant_energy ht hm hp hc (by positivity : 0 ≤ 2*C/N^2)).mono
    (inverse_bound hQ hy)
  have hk := average_energy hm b.pos hu q (radius h X)
  have he := ((hu.add hi hm hp).add ((hj.add hk hm hp).scale hD.le) hm hp).scale
    (inv_nonneg.mpr hr.le)
  apply he.mono
  unfold majorCost
  exact le_of_eq (by ring)

end FengWangKac.Sharp.Difference
