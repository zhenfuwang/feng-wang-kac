import FengWangKac.HighEnergy
import FengWangKac.WeakLocalizationGenerator

/-!
# Stationarity of the product Maxwellian

The product depends only on the conserved energy. Multiplying a compactly
supported test by this smooth function of energy commutes with the generator
almost everywhere. Integrating therefore reduces stationarity to the
vanishing of the integral of the generator on test functions.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ}

/-- The shift by N removes the constant term in each Japanese bracket. -/
def maxwellianRadial (N : ℕ) (s : ℝ) : ℝ :=
  maxwellianScale⁻¹ ^ N * exp (-(1 / 2 : ℝ) * (s - N))

theorem tensorDensity_maxwellian (V : Configuration N) :
    tensorDensity maxwellian V = maxwellianRadial N (energy V) := by
  simp only [tensorDensity, maxwellian, maxwellianRadial, energy_eq, add_sub_cancel_left,
    Finset.mul_sum, exp_sum, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem maxwellianRadial_smooth (N : ℕ) : ContDiff ℝ ∞ (maxwellianRadial N) := by
  unfold maxwellianRadial
  fun_prop

/-- The weighted generator is integrable and its Maxwellian expectation vanishes. -/
theorem integral_kacGenerator_maxwellian
    (hgen : ∀ φ : Configuration N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (kacGenerator φ) ∧ (∫ V, kacGenerator φ V) = 0)
    (φ : Configuration N → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun V => kacGenerator φ V * tensorDensity maxwellian V) ∧
      (∫ V, kacGenerator φ V * tensorDensity maxwellian V) = 0 := by
  have hψ := maxwellianRadial_smooth N
  obtain ⟨hi, he⟩ := hgen ((maxwellianRadial N ∘ energy) * φ)
    ((hψ.comp contDiff_energy).mul hφ) hc.mul_left
  have h : kacGenerator ((maxwellianRadial N ∘ energy) * φ) =ᵐ[volume]
      fun V => kacGenerator φ V * tensorDensity maxwellian V := by
    filter_upwards [kacGenerator_mul_energy_ae (hψ.differentiable (by simp)) hφ] with V hv
    rw [hv, tensorDensity_maxwellian, mul_comm]
  exact ⟨hi.congr h, (integral_congr_ae h).symm.trans he⟩

/-- Weak stationarity on the full configuration space. -/
theorem maxwellian_stationary_of_generator
    (hgen : ∀ φ : Configuration N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (kacGenerator φ) ∧ (∫ V, kacGenerator φ V) = 0) :
    IsWeakKacSolution (fun _ => tensorDensity (N := N) maxwellian) := by
  constructor
  · exact fun _ _ => ae_of_all _ fun V => (tensorDensity_pos maxwellian_pos V).le
  · exact fun _ _ => tensorDensity_mass_one integral_maxwellian
  · intro φ hφ hc t ht
    obtain ⟨hi, he⟩ := integral_kacGenerator_maxwellian hgen φ hφ hc
    refine ⟨ae_of_all _ fun _ => hi, intervalIntegrable_const, ?_⟩
    simp only [he, intervalIntegral.integral_zero, add_zero]

end FengWangKac
