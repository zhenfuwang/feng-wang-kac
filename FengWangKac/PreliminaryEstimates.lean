import FengWangKac.PreliminaryProjection
import FengWangKac.PreliminaryMomentReal
import FengWangKac.FisherMonotonicity
import FengWangKac.FisherScoreCeiling
import FengWangKac.InitialHessianBound
import FengWangKac.LandauUpperTraceLocal

/-!
# Preliminary estimates of Lemma 2.1

Choose every constant before the two derivative bounds, the solution,
the compact-interval norm bounds and time. The moment exponent is real.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac
namespace LocalLandauInputs

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {L : ℝ}

theorem fisher_basic (h : LocalLandauInputs a u) {I : ℝ} (hi : a.I₀ ≤ I)
    (t : ℝ) (ht : 0 < t) : (∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) ≤ |I| + 1 :=
  (h.fisher_le_initial t ht.le).trans (hi.trans ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one)))

theorem diffusion_lower_basic (H : ℝ) :
    ∃ c > (0 : ℝ), ∀ {a : InitialBounds}, a.H₀ ≤ H → ∀ u, LocalLandauInputs a u →
      ∀ t, 0 < t → ∀ v p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ landauQuadratic (u t) v p := by
  obtain ⟨c,hc,hl⟩ := entropy_diffusion_lower (H + log maxwellianScale + 3/2)
  refine ⟨c,hc,?_⟩
  intro a hH u h t ht
  exact hl (u t) (h.positiveDensity t ht.le) (h.continuous t ht.le)
    (h.energy t ht.le) (h.entropy_integrable t ht.le)
      ((h.entropy_le_initial t ht.le).trans (by gcongr))
    (h.classical.choose_spec.coeff_integrable t ht)

theorem polynomial_ceiling_basic (H I : ℝ) (hL : 0 < L) :
    ∃ P > (0 : ℝ), ∀ {a : InitialBounds}, a.H₀ ≤ H → a.I₀ ≤ I → a.L₀ = L →
      ∀ u, LocalLandauInputs a u → ∀ t, 0 ≤ t → ∀ v, u t v ≤ P * bracket v ^ 6 := by
  obtain ⟨c,hc,hl⟩ := diffusion_lower_basic H
  obtain ⟨P,hP,hp⟩ := fisher_weighted_density_bound_of_local_score_basic hL hc
    (by positivity : 0 < |I| + 1)
  exact ⟨P,hP,fun hH hI h₀ u h => hp h₀ u h (hl hH u h) (h.fisher_basic hI)⟩

theorem uniform_moment_basic (H I : ℝ) (hL : 0 < L) {n : ℕ} (hn : 2 ≤ n) :
    ∃ M > (0 : ℝ), ∀ {a : InitialBounds}, a.H₀ ≤ H → a.I₀ ≤ I → a.L₀ = L →
      ∀ u, LocalLandauInputs a u → ∀ t, 0 ≤ t →
        Integrable (fun v => bracket v ^ n * u t v) ∧ (∫ v, bracket v ^ n * u t v) ≤ M := by
  obtain ⟨P,hP,hp⟩ := polynomial_ceiling_basic H I hL
  obtain ⟨M,hM,hm⟩ := uniform_moment_of_ceiling_basic H hL hP hn
  exact ⟨M,hM,fun hH hI h₀ u h => hm hH h₀ u h (hp hH hI h₀ u h)⟩

theorem uniform_density_basic (H I : ℝ) (hL : 0 < L) :
    ∃ K > (0 : ℝ), ∀ {a : InitialBounds}, a.H₀ ≤ H → a.I₀ ≤ I → a.L₀ = L →
      ∀ u, LocalLandauInputs a u → ∀ t, 0 ≤ t → ∀ v, u t v ≤ K := by
  obtain ⟨c,hc,hl⟩ := diffusion_lower_basic H
  obtain ⟨M,hM,hm⟩ := uniform_moment_basic H I hL (by decide : 2 ≤ 14)
  obtain ⟨K,hK,hk⟩ := fisher_density_bound_of_local_score_basic hL hc hM
    (by positivity : 0 < |I| + 1)
  refine ⟨K,hK,?_⟩
  intro a hH hI h₀ u h
  exact hk h₀ u h (hl hH u h) (h.fisher_basic hI) (by decide : 13 ≤ 14)
    fun t ht => (hm hH hI h₀ u h t ht.le).2

end LocalLandauInputs
open LocalLandauInputs

/-- Lemma 2.1. The same C works in (2)–(4), independently of the
moment exponent in (1). The inequalities include time zero. -/
theorem preliminary_estimates (H I : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ C > (0 : ℝ), ∀ k : ℝ, 0 ≤ k → ∃ M > (0 : ℝ),
      ∀ {a : InitialBounds}, a.H₀ = H → a.I₀ = I → a.L₀ = L →
      ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ∀ t, 0 ≤ t → (Integrable (fun v => bracket v ^ k * u t v) ∧
        (∫ v, bracket v ^ k * u t v) ≤ M) ∧ PreliminaryBounds C (u t) := by
  obtain ⟨K,hK,hd⟩ := uniform_density_basic H I hL
  obtain ⟨B,hB,hb⟩ := uniform_moment_basic H I hL (by decide : 2 ≤ 14)
  obtain ⟨C,hC,hc⟩ := preliminary_bounds hK hB
  refine ⟨C,hC,?_⟩
  intro k hk
  obtain ⟨P,hP,hp⟩ := polynomial_ceiling_basic H I hL
  obtain ⟨M,hM,hm⟩ := uniform_moment_of_ceiling_real_basic H hL hP k hk
  refine ⟨M,hM,?_⟩
  intro a hH hI h₀ u σ hi hu hs hn t ht
  have h := (hu.upper_trace hi hs hn).local_inputs
  have h₁₄ := hb hH.le hI.le h₀ u h t ht
  exact ⟨hm hH.le h₀ u h (hp hH.le hI.le h₀ u h) t ht,
    hc (u t) (hu.nonneg t ht) (h.mass t ht) (hd hH.le hI.le h₀ u h t ht) h₁₄.1 h₁₄.2⟩

end FengWangKac
