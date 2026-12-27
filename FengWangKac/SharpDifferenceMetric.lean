import FengWangKac.SharpDifferenceCombined
import FengWangKac.SharpDualFourth
import FengWangKac.SharpCrossPotential

/-! # Removing the degeneracy of the collision metric at large velocity -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}
variable {N D : ℝ}
open DualFlux

theorem Scale.tail (a : Scale q N h X C) (hv : X^8 ≤ bracket v ^ 3) :
    N^4 ≤ h^2 * bracket v^(3*q) := by
  have hh := a.small
  have hn := a.n_pos
  have hx := a.x_pos
  have he : N^4 * h⁻¹^2 ≤ bracket v^(3*q) := by
    calc
      _ ≤ N^4*N^2 := by gcongr; exact a.inv
      _ = N^6 := by ring
      _ ≤ X^q := a.count_bound le_rfl
      _ ≤ (bracket v^3)^q :=
        pow_le_pow_left₀ hx.le ((le_self_pow₀ a.growth (by decide : 8 ≠ 0)).trans hv) q
      _ = _ := (pow_mul _ _ _).symm
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm (bracket v ^ (3*q))] at he
  exact he

theorem metric_split (a : Scale q N h X C) (v p : Velocity) :
    ‖p‖^2 ≤ X^8 * metricSq v p + 1/N^4 * (bracket v^(6*q) + h^4 * ‖p‖^4) := by
  have hn := a.n_pos
  have hp := bracket_pos v
  rcases le_total (bracket v^3) (X^8) with hv|hv
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (Cross.metric_major v p).trans (mul_le_mul_of_nonneg_right hv (metricSq_nonneg _ _))
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (metricSq_nonneg _ _)) ?_
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),
    show 6*q = 3*q*2 by omega,pow_mul (bracket v) (3*q)]
  refine (mul_le_mul_of_nonneg_left (a.tail hv) (sq_nonneg _)).trans ?_
  nlinarith only [sq_nonneg (bracket v^(3*q) - h^2 * ‖p‖^2),
    sq_nonneg (bracket v^(3*q)),sq_nonneg (h^2 * ‖p‖^2)]

theorem score_integrable (hs : Continuous s) (hp : ∀ v, 0 < s v)
    (hφ : Continuous φ) (ht : Tail s c Q) (hc : 0 < c)
    (ha : First.Fourth s (fun v => ‖φ v‖) A) :
    Integrable (fun v => ‖φ v‖^2 * s v) ∧ Integrable (fun v => cost φ v * s v) := by
  have hu := constant_energy ht hs.measurable (fun v => (hp v).le) hc zero_le_one
  have hi : Integrable (fun v => ‖φ v‖^2 * s v) := by
    refine (hu.int.add'' ha.1).mono' ((hφ.norm.pow 2).mul hs).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp v).le),← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hp v).le
    nlinarith only [sq_nonneg (1-‖φ v‖^2),sq_nonneg (‖φ v‖^2)]
  refine ⟨hi,hi.mono' ((cost_measurable hφ).mul hs.measurable).aestronglyMeasurable ?_⟩
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ cost φ v from metricSq_nonneg _ _) (hp v).le)]
  exact mul_le_mul_of_nonneg_right (metric_le_sq _ _) (hp v).le

end FengWangKac.Sharp.Difference
