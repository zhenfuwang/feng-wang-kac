import FengWangKac.EntropyCoercivityCovariance
import FengWangKac.LandauCoercivity

/-!
# Uniform coercivity from relative entropy, mass and energy

The lower bounds use the same bounded part of the probability density
for both the covariance and the convolved Coulomb form. No pointwise
upper bound on the original density enters the constants.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac
open EntropyCoercivity

theorem entropy_anisotropic_lower (H : ℝ) :
    ∃ c > (0:ℝ), ∀ f : Velocity → ℝ, PositiveDensity f → Continuous f →
      (∫ v, ‖v‖ ^ 2 * f v) = 3 →
      Integrable (fun v => f v * log (f v / maxwellian v)) →
      velocityEntropy f maxwellian ≤ H →
      (∀ v p, Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * f w)) →
      ∀ v p, c * (‖p‖ ^ 2 + ‖cross v p‖ ^ 2) / bracket v ^ 3 ≤ landauQuadratic f v p := by
  obtain ⟨c,hc,ha⟩ := landau_anisotropic_lower (majorant_integrable H) (majorant_nonneg H)
  refine ⟨c / 2,half_pos hc,?_⟩
  intro f hf hcont he hi hh hd v p
  obtain ⟨g,hg⟩ := exists_part hf hcont he hi hh
  let φ := fun w => ⟪p,coulomb (v-w) p⟫_ℝ
  have hb := ha g hg.nonneg hg.mass (ae_of_all _ hg.bound) v p (hg.test φ (hd v p))
  have hu : landauQuadratic g v p ≤ 2 * landauQuadratic f v p :=
    hg.compare (φ := φ) (fun w => coulomb_nonneg _ _) (hd v p)
  calc
    _ = c * (‖p‖ ^ 2 + ‖cross v p‖ ^ 2) / bracket v ^ 3 / 2 := by ring
    _ ≤ _ := (div_le_iff₀' zero_lt_two).mpr (hb.trans hu)

/-- The isotropic part alone yields the cubic radial lower bound. -/
theorem entropy_diffusion_lower (H : ℝ) :
    ∃ c > (0:ℝ), ∀ f : Velocity → ℝ, PositiveDensity f → Continuous f →
      (∫ v, ‖v‖ ^ 2 * f v) = 3 →
      Integrable (fun v => f v * log (f v / maxwellian v)) →
      velocityEntropy f maxwellian ≤ H →
      (∀ v p, Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * f w)) →
      ∀ v p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ landauQuadratic f v p := by
  obtain ⟨c,hc,ha⟩ := entropy_anisotropic_lower H
  refine ⟨c,hc,?_⟩
  intro f hf hcont he hi hh hd v p
  refine le_trans ?_ (ha f hf hcont he hi hh hd v p)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg _)) hc.le) (pow_nonneg (bracket_pos v).le _)

end FengWangKac
