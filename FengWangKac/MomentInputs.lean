import FengWangKac.MomentProfile
import FengWangKac.FiniteMoment
import FengWangKac.PolynomialInputs

/-!
# From the preliminary estimates of Lemma 2.1 to Proposition 1.6

A bounded density and a uniform high moment yield a Gaussian upper
bound on each finite interval. This gives mass conservation before
applying the absolute gradient estimate. Its constants are independent
of the interval, which gives the uniform Gaussian and logarithmic bounds.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

structure MomentInputs (a : InitialBounds) (K M : ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  initial : InitialDensity a (u 0)
  classical : ∃ σ, IsClassicalLandauSolution u σ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)
  hessian_trace : ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ)
  bounded : ∀ t, 0 ≤ t → ∀ v, u t v ≤ K
  integrable : ∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ 44 * u t v)
  moment : ∀ t, 0 ≤ t → (∫ v, bracket v ^ 44 * u t v) ≤ M

namespace MomentInputs

variable {a : InitialBounds} {K M : ℝ} {u : ℝ → Velocity → ℝ}

theorem mass (h : MomentInputs a K M u) (hK : 0 < K) (hM : 0 < M) :
    ∀ t, 0 ≤ t → (∫ v, u t v) = 1 := by
  obtain ⟨B,hB,β,hβ,r,hr,hb⟩ := finite_gaussian_upper_of_moment a hK hM
  obtain ⟨σ,hs⟩ := h.classical
  exact hs.mass_of_finite_upper h.initial h.smooth hB hβ hr
    (hb u σ h.initial hs h.bounded h.integrable h.moment)

theorem polynomial_inputs (a : InitialBounds) (hK : 0 < K) (hM : 0 < M) :
    ∃ P > (0 : ℝ), ∀ u, MomentInputs a K M u → PolynomialInputs a P u := by
  obtain ⟨P,hP,hp⟩ := polynomial_decay_of_normalized a hK hM
  refine ⟨P,hP,fun u h => ⟨h.initial,h.classical,h.smooth,h.hessian_trace,?_⟩⟩
  exact hp u _ h.initial h.classical.choose_spec h.smooth h.hessian_trace (h.mass hK hM)
    h.bounded h.integrable h.moment

theorem upper_inputs (a : InitialBounds) (hK : 0 < K) (hM : 0 < M) :
    ∃ A > (0 : ℝ), ∃ α > (0 : ℝ), ∀ u, MomentInputs a K M u → UpperInputs a A α u := by
  obtain ⟨P,hP,hp⟩ := polynomial_inputs a hK hM
  obtain ⟨A,hA,α,hα,hu⟩ := PolynomialInputs.upper_inputs a hP
  exact ⟨A,hA,α,hα,fun u h => hu u (hp u h)⟩

/-- All four pointwise inequalities with the same constants for all times. -/
theorem logarithmic_growth (a : InitialBounds) (hK : 0 < K) (hM : 0 < M) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u, MomentInputs a K M u →
      ∀ t, 0 ≤ t → ∀ v, c * exp (-C * ‖v‖ ^ 2) ≤ u t v ∧
        u t v ≤ C * exp (-c * ‖v‖ ^ 2) ∧ ‖logGradient (u t) v‖ ≤ C * bracket v ∧
        ‖logHessian (u t) v‖ ≤ C * bracket v ^ 2 := by
  obtain ⟨A,hA,α,hα,hu⟩ := upper_inputs a hK hM
  obtain ⟨c,hc,C,hC,hg⟩ := UpperInputs.logarithmic_growth a hA hα
  exact ⟨c,hc,C,hC,fun u h => hg u (hu u h)⟩

end MomentInputs
end FengWangKac
