import FengWangKac.FisherScoreCeiling
import FengWangKac.FisherMonotonicity
import FengWangKac.MomentEntropyGrowth
import FengWangKac.PolynomialEntropy

/-!
# Global density and gradient bounds from local Landau data

Entropy controls ellipticity while Fisher monotonicity supplies the
upper coefficient estimates. The weighted density ceiling first gives
uniform moments via entropy decay. This yields a constant ceiling, and
the same cylinder estimate then bounds the absolute velocity gradient.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.LocalLandauInputs

private theorem fisher_bound {a : InitialBounds} {u : ℝ → Velocity → ℝ}
    (h : LocalLandauInputs a u) (t : ℝ) (ht : 0 < t) :
    (∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) ≤ |a.I₀| + 1 :=
  (h.fisher_le_initial t ht.le).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

/-- Common diffusion and derivative bounds for every trajectory with
the given initial parameters. -/
theorem uniform_fisher_coefficients (a : InitialBounds) :
    ∃ c > (0 : ℝ), ∀ u, LocalLandauInputs a u → ∀ t, 0 < t →
      Moment.Coefficients (u t) (FisherCoefficient.upper (|a.I₀| + 1)) c := by
  obtain ⟨c,hc,hl⟩ := entropy_diffusion_lower (a.H₀ + log maxwellianScale + 3/2)
  refine ⟨c,hc,?_⟩
  intro u h t ht
  exact h.fisher_coefficients ht (h.fisher_bound t ht)
    (hl (u t) (h.positiveDensity t ht.le) (h.continuous t ht.le)
      (h.energy t ht.le) (h.entropy_integrable t ht.le) (h.entropy_le_initial t ht.le)
      (h.classical.choose_spec.coeff_integrable t ht))

/-- Uniform moments follow from the polynomial ceiling before the
constant density ceiling is known. -/
theorem uniform_moment_of_score (a : InitialBounds) {k : ℕ} (hk : 2 ≤ k) :
    ∃ M > (0 : ℝ), ∀ u, LocalLandauInputs a u → ∀ t, 0 ≤ t →
      Integrable (fun v => bracket v ^ k * u t v) ∧ (∫ v, bracket v ^ k * u t v) ≤ M := by
  have hI : 0 < |a.I₀| + 1 := by positivity
  obtain ⟨c,hc,hcoeff⟩ := uniform_fisher_coefficients a
  obtain ⟨P,hP,hp⟩ := fisher_weighted_density_bound_of_local_score a hc hI
  obtain ⟨B,hB,hb⟩ := linear_moment_of_entropy a (by decide : 4 ≤ 100)
  obtain ⟨B',hB',hb'⟩ := linear_moment_of_entropy a (show 4 ≤ 2 * k by omega)
  obtain ⟨M,hM,hm⟩ := uniform_moment_of_polynomial a hP hk hB hB'
  refine ⟨M,hM,?_⟩
  intro u h
  have hw := hp u h (fun t ht => (hcoeff u h t ht).lower) h.fisher_bound
  exact hm u h hw (hb u h) (hb' u h)

theorem uniform_moment_fourteen (a : InitialBounds) :
    ∃ M > (0 : ℝ), ∀ u, LocalLandauInputs a u → ∀ t, 0 ≤ t →
      Integrable (fun v => bracket v ^ 14 * u t v) ∧ (∫ v, bracket v ^ 14 * u t v) ≤ M :=
  uniform_moment_of_score a (by decide : 2 ≤ 14)

/-- The local profile constants do not enter the uniform density bound. -/
theorem uniform_density_bound (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∀ u, LocalLandauInputs a u → ∀ t, 0 ≤ t → ∀ v, u t v ≤ K := by
  have hI : 0 < |a.I₀| + 1 := by positivity
  obtain ⟨c,hc,hcoeff⟩ := uniform_fisher_coefficients a
  obtain ⟨M,hM,hm⟩ := uniform_moment_fourteen a
  obtain ⟨K,hK,hk⟩ := fisher_density_bound_of_local_score a hc hM hI
  refine ⟨K,hK,?_⟩
  intro u h
  exact hk u h (fun t ht => (hcoeff u h t ht).lower) h.fisher_bound (by decide : 13 ≤ 14)
    fun t ht => (hm u h t ht.le).2

/-- The absolute gradient grows at most cubically in velocity, uniformly in time. -/
theorem uniform_absolute_gradient_bound (a : InitialBounds) :
    ∃ G > (0 : ℝ), ∀ u, LocalLandauInputs a u → ∀ t, 0 ≤ t → ∀ v,
      ‖gradient (u t) v‖ ≤ G * bracket v ^ 3 := by
  obtain ⟨c,hc,hcoeff⟩ := uniform_fisher_coefficients a
  obtain ⟨K,hK,hk⟩ := uniform_density_bound a
  obtain ⟨G,hG,hg⟩ := fisher_gradient_estimate_score a
    (FisherCoefficient.upper_pos (|a.I₀| + 1)) hc
  refine ⟨G * max 1 K * √(max 1 K), by positivity, ?_⟩
  intro u h t ht
  exact hg _ (le_max_left 1 K) t u _ h.initial h.classical.choose_spec h.smooth
    h.absolute_gradient_continuous (fun s hs _ v => (hk u h s hs v).trans (le_max_right _ _))
    (hcoeff u h) t ht le_rfl

end FengWangKac.LocalLandauInputs
