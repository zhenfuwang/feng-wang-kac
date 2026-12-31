import FengWangKac.BoltzmannHSLxBase
import FengWangKac.BoltzmannHSLxScore

/-! # Uniform weighted Fisher error estimate -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v w x y z : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


def radialPrice (γ : ℝ) := 1 + (∫ z, localPower (reduced γ) z) + sobolevFactor^6

theorem radialPrice_pos (γ : ℝ) : 0 < radialPrice γ := by
  have hi : 0 ≤ ∫ z, localPower (reduced γ) z := integral_nonneg (localPower_nonneg (reduced γ))
  unfold radialPrice; positivity

theorem partner_control (hf : Datum f C a L) (γ : ℝ) :
    partnerMean γ f ≤ radialPrice γ * (1 + information f)^3 * (1 + Relaxation.moment 4 f)^3 := by
  let X := ∫ v, energyDensity (amplitude f) v
  let Y := Relaxation.moment 4 f
  let Z := ∫ z, localPower (reduced γ) z
  let A := (1+4*X)^3
  let B := (1+Y)^3
  have hX : 0 ≤ X := integral_nonneg fun _ => sq_nonneg _
  have hY : 0 ≤ Y := Relaxation.moment_nonneg hf.density _
  have hZ : 0 ≤ Z := integral_nonneg (localPower_nonneg _)
  have hA : 1 ≤ A := one_le_pow₀ (by linarith)
  have hB : 1 ≤ B := one_le_pow₀ (by linarith)
  have he : 1+Y ≤ B := le_self_pow₀ (by linarith) (by decide)
  have hw : X^3 ≤ A := pow_le_pow_left₀ hX (by linarith) _

  have hh : B ≤ A*B := le_mul_of_one_le_left (zero_le_one.trans hB) hA
  have hq : A ≤ A*B := le_mul_of_one_le_right (zero_le_one.trans hA) hB
  have hs := mul_le_mul_of_nonneg_left (hw.trans hq) (show 0 ≤ sobolevFactor^6 by positivity)
  have hz := le_mul_of_one_le_right hZ (hA.trans hq)
  change Y + (Z + 1 + sobolevFactor^6 * X^3) ≤ (1 + Z + sobolevFactor^6) * A * B
  linarith only [hs,hz,he,hh]

theorem single_charge (hf : Datum f C a L) (hγ : VerySoft γ) (hk : 0 ≤ K) :
    K * (∫ p, weightedCost f major γ p) ≤ charge (36*K*radialPrice γ) 3 f := by
  have hi := info_nonneg f
  refine (mul_le_mul_of_nonneg_left (major_bound hf hγ) hk).trans ?_
  have hp := mul_le_mul_of_nonneg_right (partner_control hf γ) hi
  have hh : 0 ≤ radialPrice γ * (1 + information f)^3 * (1 + Relaxation.moment 4 f)^3 := by
    have hP := radialPrice_pos γ
    have hm := Relaxation.moment_nonneg hf.density 4
    have hx : 0 ≤ information f :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
    positivity
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left hp hk,mul_nonneg hk hh]

/-- Both errors are bounded by one polynomial charge, independent of the
Gaussian constants and logarithmic derivative bounds of the input. -/
theorem error_bound (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) :
    ∃ K > 0, ∃ m : ℕ, ∀ ⦃C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄, Datum f C a L →
      (∫ x, mismatchCost f errorWeight x ∂(full b γ).law) ≤ charge K m f ∧
      (∫ x, baseError f x ∂(full b γ).law) ≤ charge K m f := by
  let J := b.betaTwo/4 + angleMoment b 1
  have hp : 0 < b.betaTwo / 4 := div_pos b.second_pos (by norm_num)
  have ha := angleMoment_nonneg b 1
  have hj : 0 < J := add_pos_of_pos_of_nonneg hp ha
  have hk := radialPrice_pos γ
  refine ⟨36*J*radialPrice γ,by positivity,3,?_⟩
  intro C a L f hf
  have hm := single_charge hf hγ hj.le
  have hi : 0 ≤ ∫ p, weightedCost f major γ p := integral_nonneg (weightedCost_nonneg hf major_nonneg γ)
  obtain ⟨h₁,h₂⟩ := major_mismatch hf hγ b
  constructor
  · exact (integral_mono (mismatch_int hf hγ b) h₁ (mismatch_le_major hf)).trans
      (h₂.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ha) hi).trans hm))
  exact (baseError_major hf hγ hb hν).2.trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.le) hi).trans hm)

end Fisher.Weighted
end FengWangKac.Boltzmann
