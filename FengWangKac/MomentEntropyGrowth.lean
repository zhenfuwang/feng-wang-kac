import FengWangKac.MomentEntropyInterval

/-!
# Linear moment growth from initial density parameters

The constants below are chosen before the trajectory and require
no global bound on the evolving density or any of its derivatives.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

open MomentGrowth

/-- Only the entropy and the upper Gaussian parameter enter the growth constant. -/
theorem linear_moment_of_entropy_basic (H : ℝ) {L : ℝ} (hL : 0 < L)
    {k : ℕ} (hk : 4 ≤ k) :
    ∃ B > (0 : ℝ), ∀ {a : InitialBounds}, a.H₀ ≤ H → a.L₀ = L →
      ∀ u, LocalLandauInputs a u →
      ∀ T, 0 ≤ T → Integrable (fun v => bracket v ^ k * u T v) ∧
        (∫ v, bracket v ^ k * u T v) ≤ B * (1+T) := by
  let α := 1 / L
  have hα : 0 < α := div_pos zero_lt_one hL
  let G := fun v : Velocity => bracket v ^ k * (L * exp (-α * ‖v‖ ^ 2))
  let B := |∫ v, G v| + constantTerm (k-4)
  let D := exp (entropyTerm (k-4) * (H + log maxwellianScale + 3/2))
  have hc := constantTerm_pos (k-4)
  refine ⟨D * B,by unfold D B; positivity,?_⟩
  intro a hH hL' u h T hT
  subst L
  have hi := entropy_interval (k-4) h hT
  have hj := (entropy_interval (k-4) h (le_refl 0)).1
  rw [Nat.sub_add_cancel hk] at hi hj
  rw [h.initial.velocityEntropy_maxwellian] at hi
  refine ⟨hi.1,hi.2.trans ?_⟩
  have h₀ : (∫ v, bracket v ^ k * u 0 v) ≤ ∫ v, G v := by
    refine integral_mono hj (gaussian_power k a.L₀ hα) (fun v => ?_)
    change bracket v ^ k * u 0 v ≤ bracket v ^ k * (a.L₀ * exp (-α * ‖v‖ ^ 2))
    rw [show -α * ‖v‖ ^ 2 = -‖v‖ ^ 2 / a.L₀ by unfold α; ring]
    exact mul_le_mul_of_nonneg_left (h.initial.gaussian v) (pow_pos (bracket_pos v) _).le
  rw [mul_assoc D]
  have hD : exp (entropyTerm (k-4) * (a.H₀ + log maxwellianScale + 3/2)) ≤ D := by
    unfold D
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by gcongr) (entropyTerm_pos _).le)
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le |>.trans
    (mul_le_mul_of_nonneg_right hD (by unfold B; positivity))
  unfold B
  linarith only [h₀,le_abs_self (∫ v, G v),hc,mul_nonneg (abs_nonneg (∫ v, G v)) hT]

theorem linear_moment_of_entropy (a : InitialBounds) {k : ℕ} (hk : 4 ≤ k) :
    ∃ B > (0 : ℝ), ∀ u, LocalLandauInputs a u →
      ∀ T, 0 ≤ T → Integrable (fun v => bracket v ^ k * u T v) ∧
        (∫ v, bracket v ^ k * u T v) ≤ B * (1+T) := by
  obtain ⟨B,hB,h⟩ := linear_moment_of_entropy_basic a.H₀ a.gaussian_pos hk
  exact ⟨B,hB,h (a := a) le_rfl rfl⟩

end FengWangKac
