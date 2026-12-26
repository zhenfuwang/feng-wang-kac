import FengWangKac.MomentGradient
import FengWangKac.MomentCoefficient
import FengWangKac.MomentInterpolation

/-!
# Polynomial decay from the preliminary estimates of Lemma 2.1

The proof uses only one positive moment, the supremum norm and
mass normalization. All constants are uniform in the observation time.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

theorem polynomial_decay_of_normalized (a : InitialBounds) {K M : ℝ}
    (hK : 0 < K) (hM : 0 < M) :
    ∃ P > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → (∫ v, u t v) = 1) → (∀ t, 0 ≤ t → ∀ v, u t v ≤ K) →
      (∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ 44 * u t v)) →
      (∀ t, 0 ≤ t → (∫ v, bracket v ^ 44 * u t v) ≤ M) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ P / bracket v ^ 7 := by
  obtain ⟨C,hC,c,hc,ha⟩ := moment_coefficients K M
  obtain ⟨G,hG,hg⟩ := absolute_gradient_estimate a hC hc hK
  obtain ⟨P,hP,hp⟩ := polynomial_decay_of_moment hK hG hM
  refine ⟨P,hP,?_⟩
  intro u σ hi h hs hh hm hu hint hb t ht
  have hcoef (s) (hs' : 0 < s) :=
    ha (u s) (h.nonneg s hs'.le) (hm s hs'.le) (hu s hs'.le) (hint s hs'.le) (hb s hs'.le)
  have hd : Differentiable ℝ (u t) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hi.differentiable
    · exact (h.space t ht).differentiable (by simp)
  exact hp _ (h.nonneg t ht) (hu t ht) hd (fun v =>
    (hg u σ hi h hs hh hu hcoef t ht v).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (bracket_ge_one v) (by decide)) hG.le)) (hint t ht) (hb t ht)

end FengWangKac
