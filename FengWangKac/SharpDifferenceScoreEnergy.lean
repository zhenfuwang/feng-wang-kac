import FengWangKac.SharpDifferenceMetric

/-! # A weighted score integral controls its ordinary second moment -/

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

def allowance (X N D : ℝ) := X^8 * (D + 1/N^4)

theorem allowance_le (a : Scale q N h X C) (hD : 0 ≤ D) : 1 / N^4 ≤ allowance X N D :=
  (le_add_of_nonneg_left hD).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ a.growth))

def scoreCost (c Q A : ℝ) (q : ℕ) := 1 + (Cross.tailCost c Q (6*q) + A)

theorem scoreCost_pos (hQ : 0 < Q) (hA : 0 ≤ A) (c : ℝ) (q : ℕ) : 0 < scoreCost c Q A q := by
  unfold scoreCost Cross.tailCost
  positivity

theorem score_energy (a : Scale q N h X C) (b : Control s φ q h X C)
    (ht : Tail s c Q) (hc : 0 < c) (hQ : 0 < Q) (hA : 0 ≤ A)
    (ha : First.Fourth s (fun v => ‖φ v‖) (A/h^4)) :
    Energy s (fun v => ‖φ v‖) (scoreCost c Q A q *
      allowance X N (∫ v, cost φ v * s v)) := by
  have hh := a.small
  have hq := a.q_pos
  obtain ⟨hi,hj⟩ := score_integrable b.density.continuous b.pos b.reg.continuous ht hc ha
  have hp := fun v => (b.pos v).le
  obtain ⟨hk,hl⟩ := Cross.tail_moment ht hc b.density.continuous.measurable hp
    (by positivity : 0 < 6*q)
  have hu := (hj.const_mul (X^8)).add''
    ((hk.add'' (ha.1.const_mul (h^4))).const_mul (1/N^4))
  have hw : 0 ≤ (∫ v, cost φ v * s v) :=
    integral_nonneg fun v => mul_nonneg (metricSq_nonneg _ _) (hp v)
  refine ⟨b.reg.continuous.norm.measurable,fun _ => norm_nonneg _,hi,
    (integral_mono hi hu ?_).trans ?_⟩
  · intro v
    exact (mul_le_mul_of_nonneg_right (metric_split a v (φ v)) (hp v)).trans_eq
      (by unfold DualFlux.cost; ring)
  rw [integral_add (hj.const_mul _) ((hk.add'' (ha.1.const_mul _)).const_mul _),
    integral_const_mul,integral_const_mul,integral_add hk (ha.1.const_mul _),integral_const_mul]
  have hv := (mul_le_mul_of_nonneg_left ha.2 (pow_pos hh 4).le).trans_eq
    (mul_div_cancel₀ A (pow_pos hh 4).ne')
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hl hv)
    (by positivity : 0 ≤ 1/N^4))).trans ?_
  rw [scoreCost,add_mul,one_mul,mul_comm (1/N^4)]
  have hz : 0 ≤ Cross.tailCost c Q (6*q) + A := by unfold Cross.tailCost; positivity
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity)) (mul_le_mul_of_nonneg_left (allowance_le a hw) hz)

end FengWangKac.Sharp.Difference
