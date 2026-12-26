import FengWangKac.MomentGrowthTime

/-!
# Linear moment growth before uniform Gaussian estimates

For any integer order at least four, the coefficient of time depends
only on the order and a uniform bound for the density. Local Gaussian
estimates are used only to justify testing the equation and can depend
arbitrarily on the solution and the final time.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

open MomentGrowth

/-- A Gaussian upper estimate with parameters chosen separately on every
bounded time interval. -/
def LocalGaussianUpper (g : ℝ → Velocity → ℝ) : Prop :=
  ∀ T, 0 ≤ T → ∃ A > (0:ℝ), ∃ α > (0:ℝ),
    ∀ t ∈ Icc 0 T, ∀ v, g t v ≤ A * exp (-α * ‖v‖ ^ 2)

variable {g : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {K : ℝ}

theorem IsClassicalLandauSolution.linear_moment (h : IsClassicalLandauSolution g σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry g) (Ioi 0 ×ˢ univ)) (hK : 0 < K)
    (hm : ∀ t, 0 < t → (∫ v, g t v) = 1)
    (he : ∀ t, 0 < t → (∫ v, ‖v‖ ^ 2 * g t v) = 3)
    (hb : ∀ t, 0 < t → ∀ v, g t v ≤ K) (hu : LocalGaussianUpper g)
    {k : ℕ} (hk : 4 ≤ k) (T : ℝ) (hT : 0 ≤ T) :
    Integrable (fun v => bracket v ^ k * g T v) ∧
    (∫ v, bracket v ^ k * g T v) ≤ (∫ v, bracket v ^ k * g 0 v) + MomentGrowth.slope (k-4) K * T := by
  obtain ⟨A,hA,α,hα,hg⟩ := hu T hT
  refine ⟨integrable_of_upper k (continuous_slice h hT) (h.nonneg T hT) hα
      (hg T ⟨hT,le_rfl⟩),?_⟩
  simpa only [Nat.sub_add_cancel hk] using MomentGrowth.interval (k-4) h hs hK hA hα hT
    (fun t ht => hm t ht.1) (fun t ht => he t ht.1) (fun t ht => hb t ht.1) hg

/-- Constants are fixed before choosing the solution, the local Gaussian
parameters or the horizon. In particular the order 28 supplies the
growth estimate required for the uniform moment of order 14. -/
theorem linear_moment_of_local_upper (a : InitialBounds) (hK : 0 < K) {k : ℕ} (hk : 4 ≤ k) :
    ∃ B > (0:ℝ), ∀ g σ, InitialDensity a (g 0) → IsClassicalLandauSolution g σ →
      ContDiffOn ℝ ∞ (Function.uncurry g) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → (∫ v, g t v) = 1) →
      (∀ t, 0 < t → (∫ v, ‖v‖ ^ 2 * g t v) = 3) →
      (∀ t, 0 < t → ∀ v, g t v ≤ K) → LocalGaussianUpper g →
      ∀ T, 0 ≤ T → Integrable (fun v => bracket v ^ k * g T v) ∧
        (∫ v, bracket v ^ k * g T v) ≤ B * (1+T) := by
  let α := 1 / a.L₀
  have hα : 0 < α := div_pos zero_lt_one a.gaussian_pos
  let G := fun v : Velocity => bracket v ^ k * (a.L₀ * exp (-α * ‖v‖ ^ 2))
  let B := |∫ v, G v| + MomentGrowth.slope (k-4) K + 1
  have hs₀ := slope_nonneg (k-4) K
  refine ⟨B,by unfold B; positivity,?_⟩
  intro g σ hi h hs hm he hb hu T hT
  obtain ⟨hg,hg'⟩ := h.linear_moment hs hK hm he hb hu hk T hT
  have hg₀ := (h.linear_moment hs hK hm he hb hu hk 0 le_rfl).1
  have h₀ : (∫ v, bracket v ^ k * g 0 v) ≤ ∫ v, G v := by
    refine integral_mono hg₀ (gaussian_power k a.L₀ hα) (fun v => ?_)
    change bracket v ^ k * g 0 v ≤ bracket v ^ k * (a.L₀ * exp (-α * ‖v‖ ^ 2))
    rw [show -α * ‖v‖ ^ 2 = -‖v‖ ^ 2 / a.L₀ by unfold α; ring]
    exact mul_le_mul_of_nonneg_left (hi.gaussian v) (pow_pos (bracket_pos v) _).le
  refine ⟨hg,hg'.trans ?_⟩
  unfold B
  linarith only [h₀,le_abs_self (∫ v, G v),hs₀,hT,mul_nonneg (abs_nonneg (∫ v, G v)) hT]

end FengWangKac
