import FengWangKac.MomentCoefficientLower
import FengWangKac.MomentCoefficientUpper
import FengWangKac.MomentAbsorption

/-!
# Coefficient estimates for the absolute gradient argument

The positive moment keeps a fixed amount of mass in a bounded ball.
The coefficient and derivative upper bounds use just mass and the
supremum bound. No prescribed decay profile or derivatives of the
density enter these estimates.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

/-- Each positive moment order supplies uniform constants for the
coefficient estimates in the absolute gradient argument. -/
theorem moment_coefficients_of_order (K M : ℝ) {n : ℕ} (hN : n ≠ 0) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ f : Velocity → ℝ,
      (∀ v, 0 ≤ f v) → (∫ v, f v) = 1 → (∀ v, f v ≤ K) →
      Integrable (fun v => bracket v ^ n * f v) → (∫ v, bracket v ^ n * f v) ≤ M →
      Moment.Coefficients f C c := by
  obtain ⟨c,hc,hl⟩ := MomentCoefficient.lower K M hN
  refine ⟨MomentCoefficient.upper |K|,MomentCoefficient.upper_pos (abs_nonneg _),
    c,hc,fun f hn hm hb hi hM => ?_⟩
  have hb' (v : Velocity) := (hb v).trans (le_abs_self K)
  have hf := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have he := MomentCoefficient.estimates (abs_nonneg K) hn hm hb'
  refine ⟨fun p v => (he v p).2.1,fun v p => ?_,fun v p => (he v p).1,
    fun v p => (he v p).2.2⟩
  have hj := MomentCoefficient.kernel_integrable (abs_nonneg K) hf hn hb' v p
  refine le_trans ?_ (hl f hn hm hb hi hM v p hj)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg _)) hc.le) (pow_nonneg (bracket_pos _).le _)

/-- The moment order used for the polynomial envelope of the classical solution. -/
theorem moment_coefficients (K M : ℝ) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ f : Velocity → ℝ,
      (∀ v, 0 ≤ f v) → (∫ v, f v) = 1 → (∀ v, f v ≤ K) →
      Integrable (fun v => bracket v ^ 44 * f v) → (∫ v, bracket v ^ 44 * f v) ≤ M →
      Moment.Coefficients f C c :=
  moment_coefficients_of_order K M (by decide : 44 ≠ 0)

end FengWangKac
