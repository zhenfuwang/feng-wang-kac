import FengWangKac.BoltzmannHSLxGrowth

/-! # Mismatch with energy and inverse powers of relative speed -/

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


def radialWeight (s : ℝ) (p : Pair) := pairSize p * speed p ^ (-s)

theorem radialWeight_meas (s : ℝ) : Measurable (radialWeight s) :=
  (measurable_const.add continuous_energy.measurable).mul
    (continuous_speed.measurable.pow_const (-s))

theorem radialWeight_nonneg (s : ℝ) (p : Pair) : 0 ≤ radialWeight s p :=
  mul_nonneg (pairSize_pos _).le (Real.rpow_nonneg (speed_nonneg _) _)

theorem radialWeight_outgoing (s : ℝ) (p : Pair) (σ : Direction) :
    radialWeight s (outgoing p σ) = radialWeight s p := by
  simp only [radialWeight,pairSize_outgoing,speed_outgoing]

theorem radialWeight_growth (hs : s ∈ Icc (0:ℝ) 2) (p : Pair) :
    radialWeight s p * speed p ^ 2 ≤ 2 * pairSize p ^ 2 := by
  rw [radialWeight,mul_assoc,show 2 * pairSize p ^ 2 = pairSize p * (2 * pairSize p) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (pairSize_pos _).le
  rcases (speed_nonneg p).eq_or_lt with he|he
  · rw [← he,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (by norm_num) (pairSize_pos _).le
  rw [← Real.rpow_natCast (speed p) 2,← Real.rpow_add he]
  rcases le_total (speed p) 1 with hl|hl
  · exact (Real.rpow_le_one he.le hl (by norm_num; linarith [hs.2])).trans
      (by linarith [pairSize_one p])
  refine (Real.rpow_le_rpow_of_exponent_le hl (show -s + ↑(2:ℕ) ≤ ↑(2:ℕ)
    by linarith [hs.1])).trans ?_
  rw [Real.rpow_natCast]
  unfold pairSize
  linarith [speed_sq p]

theorem radial_integrable (hf : Datum f C a L) (hγ : VerySoft γ)
    (hs : s ∈ Icc (0:ℝ) 2) : Integrable (weightedCost f (radialWeight s) γ) :=
  weightedCost_integrable hf hγ (radialWeight_nonneg s) (radialWeight_meas s)
    (by norm_num : (0:ℝ) ≤ 2) (radialWeight_growth hs)

/-- The endpoints include the energy weight and its product with the full
inverse-square relative speed. The power is interpreted a.e. off the diagonal. -/
theorem mismatch_radial (hf : Datum f C a L) (hγ : VerySoft γ)
    (hs : s ∈ Icc (0:ℝ) 2) (b : Angular) :
    Integrable (mismatchCost f (radialWeight s)) (full b γ).law ∧
      (∫ x, mismatchCost f (radialWeight s) x ∂(full b γ).law) ≤
        b.betaTwo/4 * ∫ p, weightedCost f (radialWeight s) γ p :=
  weighted_mismatch hf (radialWeight_nonneg s) (radialWeight_meas s)
    (radialWeight_outgoing s) (radial_integrable hf hγ hs) b

theorem radialWeight_zero : radialWeight 0 = pairSize := by
  funext p
  simp [radialWeight]

theorem mismatch_pairSize (hf : Datum f C a L) (hγ : VerySoft γ) (b : Angular) :
    Integrable (mismatchCost f pairSize) (full b γ).law ∧
      (∫ x, mismatchCost f pairSize x ∂(full b γ).law) ≤
        b.betaTwo/4 * ∫ p, weightedCost f pairSize γ p := by
  simpa only [radialWeight_zero] using
    mismatch_radial hf hγ (show (0:ℝ) ∈ Icc (0:ℝ) 2 by norm_num) b

end Fisher.Weighted
end FengWangKac.Boltzmann
