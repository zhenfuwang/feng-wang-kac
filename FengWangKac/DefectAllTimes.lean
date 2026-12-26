import FengWangKac.DefectApproximation
import FengWangKac.DefectLimitIntegrated
import FengWangKac.SmoothProfile

/-!
# The defect estimate including the initial slice

Only existence and a pointwise bound are required of the logarithmic
Hessian at time zero. The smooth approximations preserve all constants
needed in the defect bound uniformly over the admissible initial data.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

/-- A static estimate allowing a discontinuous logarithmic Hessian. -/
theorem defect_estimate_of_flux
    (G H K l L : ℝ) (hK : 0 < K) (hl : 0 < l) (hL : 0 < L) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f →
      Continuous f → Differentiable ℝ (logDensity f) → FluxBounds f G H →
      EntropyPair F (tensorDensity f) →
      (∀ᵐ V ∂volume, F V ≠ 0 → V ∈ lowEnergy K N) → HasWeakRelativeScore F f P →
      Integrable (dissipationDensity F P) →
      Integrable (fun V => meanFieldDefect f V * F V) ∧
      ∀ R : ℝ, 0 < R →
      integratedDefect f F ≤ dissipation F P +
        C * R * (normalizedEntropy F (tensorDensity f) + 1 / N) + C * exp (-c * R ^ 2) :=
  ims_of_smooth_approximation smooth_profile_approximation (@DefectLimit.integrated)
    G H K l L hK hl hL

/-- Proposition 3.5 on its finite domain, for every nonnegative time. -/
theorem defect_estimate_all_times
    (a : InitialBounds) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ∀ t, 0 ≤ t → ∀ {N : ℕ}, 0 < N → ∀ (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N),
      (∀ᵐ V ∂volume, 0 ≤ F V) → (∫ V, F V) = 1 →
      (∀ᵐ V ∂volume, F V ≠ 0 → V ∈ lowEnergy (energyThreshold a.L₀) N) →
      Integrable (entropyDensity F (tensorDensity (u t))) →
      HasWeakRelativeScore F (u t) P → Integrable (dissipationDensity F P) →
      Integrable (fun V => meanFieldDefect (u t) V * F V) ∧
      ∀ R : ℝ, 0 < R → integratedDefect (u t) F ≤ dissipation F P +
        C * R * (normalizedEntropy F (tensorDensity (u t)) + 1 / N) + C * exp (-c * R ^ 2) :=
  defect_all_times_of_smooth_approximation smooth_profile_approximation (@DefectLimit.integrated) a

end FengWangKac
