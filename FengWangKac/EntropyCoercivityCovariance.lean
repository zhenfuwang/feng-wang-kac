import FengWangKac.EntropyCoercivityPart

/-!
# Uniform positivity of the covariance form under an entropy bound

The normalized truncation has uniformly small mass in a narrow tube
around the kernel of any unit operator. Its contribution alone gives
the required lower bound for the original density.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

open WeightedCovariance EntropyCoercivity

private theorem normalized_operator {H : ℝ} {f g : Velocity → ℝ} (h : EntropyCoercivity.Part H f g)
    {n : ℕ} (hn : 0 < n) (T : Operator)
    (ht : (∫ v, tube (majorant H) n T v) < 1 / 2)
    (hi : Integrable (fun v => ‖T v‖ ^ 2 * f v)) :
    1 / (4 * (n:ℝ)) ≤ ∫ v, ‖T v‖ ^ 2 * f v := by
  have hg := majorant_integrable H
  have ht' := hg.mono' (tube_meas hg n T) (ae_of_all _ (tube_bound (majorant_nonneg H) n T))
  have hj := h.test (fun v => ‖T v‖ ^ 2) hi
  have hk := h.compare (φ := fun v => ‖T v‖ ^ 2) (fun v => sq_nonneg _) hi
  have hp (v : Velocity) : g v ≤ tube (majorant H) n T v + n * (‖T v‖ ^ 2 * g v) := by
    have he : (1 - n * ‖T v‖ ^ 2) * g v ≤ tube (majorant H) n T v :=
      mul_le_mul (le_max_left _ _) (h.bound v) (h.nonneg v) (le_max_right _ _)
    linarith only [he]
  have hc := integral_mono h.integrable (ht'.add'' (hj.const_mul (n:ℝ))) hp
  rw [h.mass,integral_add ht' (hj.const_mul _),integral_const_mul] at hc
  rw [div_le_iff₀ (by positivity)]
  linarith only [hc,ht,mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg n)]

/-- Uniform lower bound in every linear direction, including operators
with a nontrivial kernel. -/
theorem entropy_covariance_lower (H : ℝ) :
    ∃ c > (0:ℝ), ∀ f : Velocity → ℝ, PositiveDensity f → Continuous f →
      (∫ v, ‖v‖ ^ 2 * f v) = 3 →
      Integrable (fun v => f v * log (f v / maxwellian v)) →
      velocityEntropy f maxwellian ≤ H →
      ∀ T : Velocity →L[ℝ] Velocity, c * ‖T‖ ^ 2 ≤ ∫ v, ‖T v‖ ^ 2 * f v := by
  obtain ⟨n,hn,ht⟩ := tube_small (majorant_integrable H) (majorant_nonneg H)
  refine ⟨1 / (4 * (n:ℝ)),by positivity,?_⟩
  intro f hf hc he hi hh T
  by_cases hz : T = 0
  · simp [hz]
  obtain ⟨g,hg⟩ := exists_part hf hc he hi hh
  let Y : Operator := ‖T‖⁻¹ • T
  have hY := ht Y (norm_smul_inv_norm (𝕜 := ℝ) hz)
  have h := normalized_operator hg hn Y hY (integrable_operator hc (fun v => (hf.pos v).le) he Y)
  have heq : (fun v => ‖T v‖ ^ 2 * f v) = fun v => ‖T‖ ^ 2 * (‖Y v‖ ^ 2 * f v) := by
    funext v
    have hT : ‖T‖ • Y = T := smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _
    conv_lhs => rw [← hT]
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_pow,mul_assoc]
  rw [heq,integral_const_mul,mul_comm (1 / _)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem entropy_cross_lower (H : ℝ) :
    ∃ c > (0:ℝ), ∀ f : Velocity → ℝ, PositiveDensity f → Continuous f →
      (∫ v, ‖v‖ ^ 2 * f v) = 3 →
      Integrable (fun v => f v * log (f v / maxwellian v)) →
      velocityEntropy f maxwellian ≤ H →
      ∀ x : Velocity, c * ‖x‖ ^ 2 ≤ ∫ v, ‖cross v x‖ ^ 2 * f v := by
  obtain ⟨c,hc,h⟩ := entropy_covariance_lower H
  refine ⟨c/2,by positivity,?_⟩
  intro f hf hg he hi hh x
  refine le_trans ?_ (h f hf hg he hi hh (cross.flip x).toContinuousLinearMap)
  linarith only [mul_le_mul_of_nonneg_left (cross_operator_bound x) hc.le]

end FengWangKac
