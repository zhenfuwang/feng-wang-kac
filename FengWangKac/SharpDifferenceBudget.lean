import FengWangKac.SharpDifferenceSample
import FengWangKac.SharpBalanceTrajectory

/-! # Absorption of the radius loss by the short distance gain -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}
open DualFlux
variable {r : ℕ} {D K t : ℝ}

theorem allowance_budget (hn : 0 < n) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hK : A ≤ K^2) (hr : 0 < r) (ht : 0 < t) (hrt : r ≤ 2*t) (hη : η < 1/(100*t)) :
    let X := factor n η
    let R := radius (smoothingRadius n η) X
    shortScale n r * (R⁻¹^2 * (A * allowance X n D)) ≤ Balance.budget n K D := by
  intro X R
  have he : shortScale n r * (R⁻¹*X^4)^2 ≤ 1 := by
    unfold R X
    rw [radius_factor hn]
    exact shortScale_gain hn hr ht hrt hη
  have hb : D + 1/(n:ℝ)^4 ≤ (√D + 1/(n:ℝ)^2)^2 := by
    have hs : (1/(n:ℝ)^2)^2 = 1/(n:ℝ)^4 := by rw [div_pow,one_pow,← pow_mul]
    nlinarith only [hs,sq_sqrt hD,show 0 ≤ √D * (1/(n:ℝ)^2) by positivity]
  rw [Balance.budget,mul_pow]
  apply le_trans _ (mul_le_mul hK hb (by positivity) (by positivity))
  apply le_trans _ (mul_le_of_le_one_left (by positivity) he)
  unfold allowance
  exact le_of_eq (by ring)

theorem sample_bound {x : Sample l L G H c Q} (hc : 0 < c) (hQ : 0 < Q)
    (hA : 0 ≤ A) (ha : First.Fourth x.sum (fun v => ‖First.phi x.g x.now.ref v‖) (A/x.now.h^4))
    (hn : 0 < n) (hx : x.now.h = smoothingRadius n η)
    (a : Scale q n x.now.h (factor n η) C)
    (b : Control x.sum (First.phi x.g x.now.ref) q x.now.h (factor n η) C)
    (hD : 0 < D) (hi : Interpolation q D) (hr : 0 < r) (ht : 0 < t)
    (hrt : r ≤ 2*t) (hη : η < 1/(100*t))
    (hK : majorCost c Q C D (scoreCost c Q A q) q ≤ K^2) :
    ∃ W, DifferenceBound n r x.now.ref x.g (First.phi x.g x.now.ref) W
      (Balance.budget n K (Cross.firstAction x.g x.now.ref)) := by
  have hu := sample_energy hc hQ hA ha a b hD
  refine ⟨_,hu.meas,hu.pos,all_pairs a b hD hi,hu.int,
    (mul_le_mul_of_nonneg_left hu.bound (shortScale_pos hn r).le).trans ?_⟩
  rw [hx]
  exact allowance_budget hn (Cross.firstAction_nonneg x.nonneg x.now.positive)
    (majorCost_nonneg hQ.le (scoreCost_pos hQ hA c q).le _ _ _ _) hK hr ht hrt hη

end FengWangKac.Sharp.Difference
