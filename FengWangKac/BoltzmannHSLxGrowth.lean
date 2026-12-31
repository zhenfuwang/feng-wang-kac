import FengWangKac.BoltzmannHSLxMismatch
import FengWangKac.BoltzmannFisherScoreBound
import FengWangKac.BoltzmannFisherWeights

/-! # Integrability with polynomial and singular weights -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v w x y z : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


theorem squares_bound (hf : Datum f C a L) (p : Pair) :
    squares f p ≤ 2 * L^2 * pairSize p := by
  have h₁ := (score_square hf.control p.1).trans
    (mul_le_mul_of_nonneg_left (pairSize_left p) (sq_nonneg _))
  have h₂ := (score_square hf.control p.2).trans
    (mul_le_mul_of_nonneg_left (pairSize_right p) (sq_nonneg _))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem weightedCost_growth {n : ℕ} (hf : Datum f C a L)
    (hk : 0 ≤ K)
    (hp : ∀ p, W p * speed p ^ 2 ≤ K * pairSize p ^ n) (p : Pair) (γ : ℝ) :
    weightedCost f W γ p ≤
      K * C^2 * (2*L^2) * (pairBell a p * pairSize p ^ (n+1)) * speed p ^ γ := by
  have hh : 0 ≤ product f f p := mul_nonneg (hf.density.pos _).le (hf.density.pos _).le
  have hg : 0 ≤ squares f p := by unfold squares; positivity
  have hs := speed_nonneg p
  have hr := pairSize_pos p
  have ha : 0 ≤ pairBell a p := (exp_pos _).le
  rw [weightedCost,mul_assoc (speed p ^ γ) (W p)]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hp p)
    (Real.rpow_nonneg hs γ)) (hf.slice.bounds.pair_upper p) hh (by positivity))
    (squares_bound hf p) hg (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

theorem weightedCost_integrable {n : ℕ} (hf : Datum f C a L) (hγ : VerySoft γ)
    (hw : ∀ p, 0 ≤ W p) (hm : Measurable W) (hk : 0 ≤ K)
    (hp : ∀ p, W p * speed p ^ 2 ≤ K * pairSize p ^ n) :
    Integrable (weightedCost f W γ) := by
  obtain ⟨d,hd,M,hM,he⟩ := polynomial_envelope hf.decay (n+1)
  refine ((envelope_integrable hd hγ).const_mul (K*C^2*(2*L^2)*M)).mono'
    (weightedCost_meas hf hm γ).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (weightedCost_nonneg hf hw γ p)]
  refine (weightedCost_growth hf hk hp p γ).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he p) (by positivity))
    (Real.rpow_nonneg (speed_nonneg _) γ)).trans_eq (by unfold envelope; ring)

end Fisher.Weighted
end FengWangKac.Boltzmann
