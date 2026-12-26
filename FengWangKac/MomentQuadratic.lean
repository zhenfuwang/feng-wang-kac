import FengWangKac.FiniteMoment
import FengWangKac.PolynomialMass
import FengWangKac.MomentGradient
import FengWangKac.MomentCoefficient
import FengWangKac.MomentQuadraticInterpolation

/-!
# Uniform decay from moment bounds and mass conservation

The cubic growth bound for the absolute gradient gives decay of order
`k / 4` assuming a bounded moment of order `k + 9`. For instance, the
fourteenth moment gives exponent 5/4 and the seventeenth gives exponent 2.
Constants are fixed before choosing the trajectory or the observation time.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

theorem moment_decay_of_normalized (k : ℕ) (a : InitialBounds) {K M : ℝ}
    (hK : 0 < K) (hM : 0 < M) :
    ∃ P > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → (∫ v, u t v) = 1) → (∀ t, 0 ≤ t → ∀ v, u t v ≤ K) →
      (∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ (k + 9) * u t v)) →
      (∀ t, 0 ≤ t → (∫ v, bracket v ^ (k + 9) * u t v) ≤ M) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ P / bracket v ^ ((k : ℝ) / 4) := by
  obtain ⟨C,hC,c,hc,ha⟩ := moment_coefficients_of_order K M (by omega : k + 9 ≠ 0)
  obtain ⟨G,hG,hg⟩ := absolute_gradient_estimate a hC hc hK
  obtain ⟨P,hP,hp⟩ := decay_of_cubic_gradient k hK hG hM
  refine ⟨P,hP,?_⟩
  intro u σ hi h hs hh hm hu hint hb t ht
  have hcoef (s) (hs' : 0 < s) :=
    ha (u s) (h.nonneg s hs'.le) (hm s hs'.le) (hu s hs'.le) (hint s hs'.le) (hb s hs'.le)
  have hd : Differentiable ℝ (u t) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hi.differentiable
    · exact (h.space t ht).differentiable (by simp)
  exact hp _ (h.nonneg t ht) (hu t ht) hd (hg u σ hi h hs hh hu hcoef t ht)
    (hint t ht) (hb t ht)

/-- A uniform inverse quadratic envelope from a seventeenth moment. -/
theorem quadratic_decay_of_normalized (a : InitialBounds) {K M : ℝ}
    (hK : 0 < K) (hM : 0 < M) :
    ∃ P > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → (∫ v, u t v) = 1) → (∀ t, 0 ≤ t → ∀ v, u t v ≤ K) →
      (∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ 17 * u t v)) →
      (∀ t, 0 ≤ t → (∫ v, bracket v ^ 17 * u t v) ≤ M) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ P / bracket v ^ 2 := by
  obtain ⟨P,hP,hp⟩ := moment_decay_of_normalized 8 a hK hM
  refine ⟨P,hP,?_⟩
  intro u σ hi h hs hh hm hu hint hb t ht v
  have hx := hp u σ hi h hs hh hm hu hint hb t ht v
  rw [show (↑(8 : ℕ) : ℝ) / 4 = ↑(2 : ℕ) by norm_num, Real.rpow_natCast] at hx
  exact hx

/-- The initial normalization propagates under the same moment bound. -/
theorem moment_decay_of_bounded (k : ℕ) (a : InitialBounds) {K M : ℝ}
    (hK : 0 < K) (hM : 0 < M) :
    ∃ P > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ K) →
      (∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ (k + 9) * u t v)) →
      (∀ t, 0 ≤ t → (∫ v, bracket v ^ (k + 9) * u t v) ≤ M) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ P / bracket v ^ ((k : ℝ) / 4) := by
  obtain ⟨B,hB,β,hβ,r,hr,hb⟩ := finite_gaussian_upper_of_order a hK hM (by omega : 4 ≤ k + 9)
  obtain ⟨P,hP,hp⟩ := moment_decay_of_normalized k a hK hM
  refine ⟨P,hP,?_⟩
  intro u σ hi h hs hh hu hint hm
  have hmass := h.mass_of_finite_upper hi hs hB hβ hr (hb u σ hi h hu hint hm)
  exact hp u σ hi h hs hh hmass hu hint hm

end FengWangKac
