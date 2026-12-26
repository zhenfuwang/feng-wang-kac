import FengWangKac.ParticleMollifierBasic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# L² contraction of particle mollification

The triangle inequality and the scalar inequality 2ab ≤ a² + b²
give Jensen's inequality against the translated probability kernel.
Integrating in the observation velocity preserves the square majorant's
mass and yields a contraction for arbitrary real normed targets.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Configuration N → E}

theorem particleMollify_norm_le (n : ℕ) (g : Configuration N → E) (V : Configuration N) :
    ‖particleMollify n g V‖ ≤ particleMollify n (fun W => ‖g W‖) V := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with W
  rw [norm_smul,Real.norm_of_nonneg (particleBump_nonneg _ _),smul_eq_mul]

/-- Pointwise Jensen inequality, including vector-valued inputs. -/
theorem particleMollify_sq_pointwise (hg : MemLp g 2 volume) (n : ℕ) (V : Configuration N) :
    ‖particleMollify n g V‖ ^ 2 ≤ particleMollify n (fun W => ‖g W‖ ^ 2) V := by
  let r := ‖particleMollify n g V‖
  let u := fun W => particleBump n (V-W)
  have hu : (∫ W, u W) = 1 := particleBump_shift_mass n V
  have hi := Integrable.of_integral_ne_zero (hu.trans_ne one_ne_zero)
  have h₁ : Integrable (fun W => u W * ‖g W‖) :=
    particleMollify_integrand (hg.norm.locallyIntegrable (by norm_num)) n V
  have h₀ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have h₂ : Integrable (fun W => u W * ‖g W‖ ^ 2) :=
    particleMollify_integrand h₀.locallyIntegrable n V
  have he (W : Configuration N) :
      2 * r * (u W * ‖g W‖) ≤ u W * ‖g W‖ ^ 2 + r ^ 2 * u W := by
    have hp : 0 ≤ u W := particleBump_nonneg _ _
    linarith only [mul_nonneg hp (sq_nonneg (‖g W‖ - r))]
  have hb := integral_mono (h₁.const_mul (2 * r)) (h₂.add (hi.const_mul (r ^ 2))) he
  rw [integral_add' h₂ (hi.const_mul _),integral_const_mul,integral_const_mul,hu,mul_one] at hb
  have hl : r ≤ ∫ W, u W * ‖g W‖ := particleMollify_norm_le n g V
  change r ^ 2 ≤ ∫ W, u W * ‖g W‖ ^ 2
  have hr : 0 ≤ r := norm_nonneg _
  linarith only [hb,mul_le_mul_of_nonneg_left hl hr]

theorem particleMollify_sq_integrable (hg : MemLp g 2 volume) (n : ℕ) :
    Integrable (fun V => ‖particleMollify n g V‖ ^ 2) := by
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hc := (particleMollify_smooth (hg.locallyIntegrable (by norm_num)) n).continuous
  refine (particleMollify_integrable hi n).mono' (hc.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with V
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact particleMollify_sq_pointwise hg n V

theorem particleMollify_memLp (hg : MemLp g 2 volume) (n : ℕ) :
    MemLp (particleMollify n g) 2 volume :=
  (memLp_two_iff_integrable_sq_norm
    (particleMollify_smooth (hg.locallyIntegrable (by norm_num)) n).continuous.aestronglyMeasurable).mpr
    (particleMollify_sq_integrable hg n)

theorem particleMollify_sq_le (hg : MemLp g 2 volume) (n : ℕ) :
    (∫ V, ‖particleMollify n g V‖ ^ 2) ≤ ∫ V, ‖g V‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  exact (integral_mono (particleMollify_sq_integrable hg n) (particleMollify_integrable hi n)
    (particleMollify_sq_pointwise hg n)).trans_eq (particleMollify_integral hi n)

end FengWangKac
