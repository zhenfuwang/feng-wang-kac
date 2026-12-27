import FengWangKac.SharpDifferenceScoreEnergy

/-! # Cost of the two point majorant at an arbitrary smoothed sample -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}
variable {N D : ℝ}

theorem sample_fourth (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c) (hQ : 0 < Q) :
    ∃ A ≥ (0:ℝ), ∀ x : Sample l L G H c Q,
      First.Fourth x.sum (fun v => ‖First.phi x.g x.now.ref v‖) (A/x.now.h^4) := by
  choose B hB hb using fun i =>
    Sample.relative_score hl hL G H hc hQ [] i (4:ℝ) (by norm_num)
  refine ⟨3 * ∑ i, B i,mul_nonneg (by norm_num) (sum_nonneg fun i _ => (hB i).le),
    fun x => ?_⟩
  have ht := Balance.phi_cont x.smooth x.now.smooth x.nonneg x.now.positive
  apply First.fourth_of_moments x.now.small x.sum_smooth.continuous ht.continuous
    (fun z => (x.positive z).le)
  intro i
  simpa only [nil,List.length_nil,zero_add,pow_one] using hb i x

theorem sample_energy {x : Sample l L G H c Q} (hc : 0 < c) (hQ : 0 < Q)
    (hA : 0 ≤ A) (ha : First.Fourth x.sum (fun v => ‖First.phi x.g x.now.ref v‖) (A/x.now.h^4))
    (a : Scale q N x.now.h X C) (b : Control x.sum (First.phi x.g x.now.ref) q x.now.h X C)
    (hD : 0 < D) :
    Energy x.sum (majorant x.sum (First.phi x.g x.now.ref) q (radius x.now.h X) N C D)
      ((radius x.now.h X)⁻¹^2 * (majorCost c Q C D (scoreCost c Q A q) q *
        allowance X N (Cross.firstAction x.g x.now.ref))) := by
  have he := score_energy a b x.tail hc hQ hA ha
  have hp := Cross.firstAction_nonneg x.nonneg x.now.positive
  exact major_energy a b x.tail hc hQ.le hD he (allowance_le a hp)

end FengWangKac.Sharp.Difference
