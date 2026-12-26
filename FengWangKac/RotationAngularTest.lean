import FengWangKac.RotationGap
import FengWangKac.RotationEnergy

/-! # Weighted angular tests for the Fisher variation -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.Rotation

variable {ρ F g : Velocity → ℝ}

theorem Weight.int_mul (h : Weight ρ) (hg : Continuous g) :
    Integrable (fun x => ρ x * g x) :=
  (h.smooth.continuous.mul hg).integrable_of_hasCompactSupport h.compact.mul_right

theorem Weight.lap_test (h : Weight ρ) (hF : ContDiff ℝ ∞ F) (hp : ∀ x, 0 < F x)
    (hg : ContDiff ℝ ∞ g) :
    (∫ x, ρ x * (lap F x * g x)) =
      -∑ i, ∫ x, ρ x * (F x * X i (logDensity F) x * X i g x) := by
  have h₁ (i : Fin 3) : Integrable (fun x => ρ x * (X i (X i F) x * g x)) :=
    h.int_mul ((X_smooth i (X_smooth i hF)).continuous.mul hg.continuous)
  have h₂ (i : Fin 3) (x : Velocity) : F x * X i (logDensity F) x = X i F x := by
    unfold X logDensity
    rw [fderiv.log (hF.differentiable (by simp) x) (hp x).ne']
    simp [(hp x).ne']
  simp only [lap,sum_mul,mul_sum,h₂]
  rw [integral_finset_sum _ (fun i _ => h₁ i),← sum_neg_distrib]
  exact sum_congr rfl fun i _ => h.ibp i (X_smooth i hF) hg

theorem Weight.angular_remainder (h : Weight ρ)
    (hF : ContDiff ℝ ∞ F) (hp : ∀ x, 0 < F x) (he : ∀ x, F (-x) = F x) :
    0 ≤ ∑ j, ∫ x, ρ x * (F x * (angularEnergy (X j (logDensity F)) x -
      12/5 * (X j (logDensity F) x)^2)) := by
  have hl : ContDiff ℝ ∞ (logDensity F) := hF.log fun x => (hp x).ne'
  have hi (i j : Fin 3) := h.int_mul
    (hF.continuous.mul ((X_smooth i (X_smooth j hl)).continuous.pow 2))
  have hj (j : Fin 3) := h.int_mul (hF.continuous.mul ((X_smooth j hl).continuous.pow 2))
  have hu := h.log_coercivity hF hp he
  rw [sum_comm] at hu
  refine le_trans (sub_nonneg.mpr hu) ?_
  rw [mul_sum,← sum_sub_distrib]
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  change (∑ i, ∫ x, ρ x * (F x * (X i (X j (logDensity F)) x)^2)) -
    12/5 * (∫ x, ρ x * (F x * (X j (logDensity F) x)^2)) = _
  rw [← integral_finset_sum _ (fun i _ => hi i j), ← integral_const_mul,
    ← integral_sub (integrable_finset_sum _ (fun i _ => hi i j)) ((hj j).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [angularEnergy,mul_sub,mul_sum]
  ring

end FengWangKac.Rotation
