import FengWangKac.SharpTailBasic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Lower bounds for the truncated power and its logarithm

Integrating the tangent to the power at ratio 1/2 is sufficient even
if the reference and the particle law have different truncated masses.
The constant is uniform in all cutoffs that retain at least half the
particle mass.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L B p q : ℝ}

private theorem tangent_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : 1 ≤ p) :
    2 * p * x - (p - 1) * y ≤ (2:ℝ)^p * (y * (x / y)^p) := by
  have ht := one_add_mul_self_le_rpow_one_add
    (s := 2 * (x / y) - 1) (by linarith only [div_pos hx hy]) hp
  rw [add_sub_cancel,Real.mul_rpow (by positivity) (by positivity)] at ht
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht hy.le).trans_eq (by ring))
  field_simp
  exact le_of_eq (by ring)

theorem PowerEnvelope.truncatedPower_lower (hP : PowerEnvelope l L P)
    (hG : PowerEnvelope l L G) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hi : IntegrableOn (powerDensity P G p) (lowEnergy B N))
    (hm : 1 / 2 ≤ ∫ V in lowEnergy B N, P V) :
    (2 : ℝ)^(-q) ≤ truncatedPower P G B p := by
  have h₀ := hP.integrable.integrableOn (s := lowEnergy B N)
  have h₁ := hG.integrable.integrableOn (s := lowEnergy B N)
  have h₂ : (∫ V in lowEnergy B N, G V) ≤ 1 :=
    (setIntegral_le_integral hG.integrable hG.nonneg).trans_eq hG.mass
  have h := integral_mono_ae ((h₀.const_mul (2 * p)).sub (h₁.const_mul (p - 1)))
    (hi.const_mul ((2 : ℝ)^p)) (by
      filter_upwards [ae_restrict_of_ae hP.pos,ae_restrict_of_ae hG.pos] with V hv hw
      exact tangent_half hv hw hp)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (h₀.const_mul (2 * p)) (h₁.const_mul (p - 1)),integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  refine (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
    (neg_le_neg hpq)).trans ?_
  rw [Real.rpow_neg (by norm_num),inv_eq_one_div,div_le_iff₀' (by positivity)]
  unfold truncatedPower
  linarith only [h,mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*p by linarith),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp)]

theorem PowerEnvelope.log_truncatedPower_lower (hP : PowerEnvelope l L P)
    (hG : PowerEnvelope l L G) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hi : IntegrableOn (powerDensity P G p) (lowEnergy B N))
    (hm : 1 / 2 ≤ ∫ V in lowEnergy B N, P V) :
    -q * log 2 ≤ log (truncatedPower P G B p) := by
  have h := log_le_log (by positivity) (hP.truncatedPower_lower hG hp hpq hi hm)
  rwa [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at h

end FengWangKac.Sharp
