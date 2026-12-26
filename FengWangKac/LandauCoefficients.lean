import FengWangKac.Barrier
import FengWangKac.LandauCoercivity
import FengWangKac.LandauUpper

/-!
# Coefficient bounds and positivity from a Gaussian upper estimate

The finite-time comparison uses only the upper coefficient estimate.
This gives strict positivity before any use of mass conservation.
The radial lower bound follows from unit mass and the same envelope.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

variable {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {A α : ℝ} {a : InitialBounds}

theorem IsClassicalLandauSolution.positive (h : IsClassicalLandauSolution f σ)
    (h₀ : InitialDensity a (f 0)) (hA : 0 < A) (hα : 0 < α)
    (hu : ∀ t, 0 ≤ t → ∀ᵐ v ∂volume, f t v ≤ A * exp (-α * ‖v‖ ^ 2)) :
    ∀ t, 0 ≤ t → ∀ v, 0 < f t v := by
  obtain ⟨C,hC,hup⟩ := landau_upper A α hA hα
  have hbar := h.finite_gaussian_lower hC
    (fun t ht => hup (f t) (h.nonneg t ht.le) (hu t ht.le))
    (exp_pos _) (mul_pos zero_lt_two a.gradient_pos) h₀.gaussian_lower
  exact fun t ht v => (gaussianBarrier_pos (exp_pos _) _ _ _ _).trans_le (hbar t ht v)

theorem landau_coefficients_of_gaussian (hA : 0 < A) (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ f σ, IsClassicalLandauSolution f σ →
      (∀ t, 0 ≤ t → (∫ v, f t v) = 1) →
      (∀ t, 0 ≤ t → ∀ᵐ v ∂volume, f t v ≤ A * exp (-α * ‖v‖ ^ 2)) →
      LandauCoefficientBounds f C c := by
  obtain ⟨C, hC, hup⟩ := landau_upper A α hA hα
  obtain ⟨c, hc, hlo⟩ := landau_anisotropic_lower ((gaussian_integrable_velocity hα).const_mul A)
    (fun _ => mul_nonneg hA.le (exp_pos _).le)
  refine ⟨C,hC,c,hc,fun f σ h hm hu => ⟨hC,hc,
    fun t ht => hup (f t) (h.nonneg t ht.le) (hu t ht.le), ?_⟩⟩
  intro t ht v
  simpa using hlo (f t) (h.nonneg t ht.le) (hm t ht.le) (hu t ht.le) v v
    (h.coeff_integrable t ht v v)

end FengWangKac
