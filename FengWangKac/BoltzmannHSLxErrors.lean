import FengWangKac.BoltzmannHSLxRadial
import FengWangKac.BoltzmannHSEwWork

/-! # Error densities for the fourth-order weighted Fisher estimate -/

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


def errorWeight (p : Pair) := pairSize p + pairSize p / speed p

def baseError (f : Velocity → ℝ) (x : Event) :=
  pairSize (before x)^2 * speed (before x) * product f f (before x) *
    (‖logGradient f (before x).1‖^2 + ‖logGradient f (before x).2‖^2) *
    ‖(incoming (before x) : Velocity) - (x.2 : Velocity)‖

/-- A common shell weight for the mismatch and the linear angular error. -/
def major (p : Pair) := pairSize p * errorWeight p

theorem errorWeight_nonneg (p : Pair) : 0 ≤ errorWeight p :=
  add_nonneg (pairSize_pos p).le (div_nonneg (pairSize_pos p).le (speed_nonneg p))

theorem errorWeight_meas : Measurable errorWeight :=
  (measurable_const.add continuous_energy.measurable).add
    ((measurable_const.add continuous_energy.measurable).div continuous_speed.measurable)

theorem errorWeight_outgoing (p : Pair) (σ : Direction) : errorWeight (outgoing p σ) =
    errorWeight p := by simp [errorWeight]

theorem major_meas : Measurable major :=
  (measurable_const.add continuous_energy.measurable).mul errorWeight_meas

theorem major_nonneg (p : Pair) : 0 ≤ major p :=
  mul_nonneg (pairSize_pos _).le (errorWeight_nonneg _)

theorem major_ge (p : Pair) : errorWeight p ≤ major p :=
  le_mul_of_one_le_left (errorWeight_nonneg _) (pairSize_one _)

theorem major_outgoing (p : Pair) (σ : Direction) : major (outgoing p σ) = major p := by
  simp only [major,errorWeight_outgoing,pairSize_outgoing]

theorem major_swap (p : Pair) : major p.swap = major p := by simp [major,errorWeight]

theorem major_speed (p : Pair) : major p * speed p^2 =
    pairSize p^2 * (speed p^2+speed p) := by
  rw [major,errorWeight]
  rcases (speed_nonneg p).eq_or_lt with he|he
  · simp [← he]
  field_simp

theorem major_growth (p : Pair) : major p * speed p ^ 2 ≤ 5 * pairSize p ^ 3 := by
  rw [major_speed,show 5 * pairSize p ^ 3 = pairSize p^2 * (5*pairSize p) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [pairSize]
  linarith [speed_sq p,sq_nonneg (speed p - 1),energy_nonneg p]

theorem major_int (hf : Datum f C a L) (hγ : VerySoft γ) :
    Integrable (weightedCost f major γ) :=
  weightedCost_integrable hf hγ major_nonneg major_meas (by norm_num) major_growth

theorem major_mismatch (hf : Datum f C a L) (hγ : VerySoft γ) (b : Angular) :
    Integrable (mismatchCost f major) (full b γ).law ∧
      (∫ x, mismatchCost f major x ∂(full b γ).law) ≤
        b.betaTwo/4 * ∫ p, weightedCost f major γ p :=
  weighted_mismatch hf major_nonneg major_meas major_outgoing (major_int hf hγ) b

theorem mismatch_le_major (hf : Datum f C a L) (x : Event) :
    mismatchCost f errorWeight x ≤ mismatchCost f major x := by
  refine mul_le_mul_of_nonneg_right (major_ge _) ?_
  have hp (p : Pair) : 0 ≤ product f f p :=
    mul_nonneg (hf.density.pos _).le (hf.density.pos _).le
  exact div_nonneg (sq_nonneg _) (add_nonneg (hp _) (hp _))

theorem mismatch_int (hf : Datum f C a L) (hγ : VerySoft γ) (b : Angular) :
    Integrable (mismatchCost f errorWeight) (full b γ).law := by
  refine (major_mismatch hf hγ b).1.mono' (mismatchCost_meas hf errorWeight_meas).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mismatchCost_nonneg hf errorWeight_nonneg _)]
  exact mismatch_le_major hf _

end Fisher.Weighted
end FengWangKac.Boltzmann
