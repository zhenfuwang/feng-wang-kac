import FengWangKac.Continuum
import FengWangKac.GroundState
import FengWangKac.DissipationCutoff

/-!
# Direct dissipation estimate for Lemma 6.2

A Gaussian envelope permits truncation after applying continuum
coercivity and the transformed Gaussian Poincare estimate. This proves
the required differential inequality without a separate entropy
production assumption.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

private theorem dissipation_algebra {H I P D c C A r R d : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hA : 0 < A) (hR : 0 < R) (hD : 0 ≤ D)
    (hd : 0 < d) (h₁ : d ≤ c / (16 * C)) (h₂ : d ≤ r)
    (hi : H ≤ C * I) (hp : c * I ≤ P) (ht : P ≤ 16 * R ^ 3 * D + A * exp (-r * R ^ 2)) :
    d / R ^ 3 * (H - C / c * A * exp (-d * R ^ 2)) ≤ D := by
  have ha : H ≤ C / c * (16 * R ^ 3 * D + A * exp (-r * R ^ 2)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_right hi hc.le,mul_le_mul_of_nonneg_left (hp.trans ht) hC.le]
  have hb : exp (-r * R ^ 2) ≤ exp (-d * R ^ 2) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h₂) (sq_nonneg _))
  have he : H - C / c * A * exp (-d * R ^ 2) ≤ C / c * (16 * R ^ 3 * D) := by
    linarith only [ha,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C / c * A)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ d / R ^ 3)).trans ?_
  rw [show d / R ^ 3 * (C / c * (16 * R ^ 3 * D)) = d * (16 * C) / c * D by field_simp]
  exact mul_le_of_le_one_left hD ((div_le_one hc).mpr ((le_div_iff₀ (by positivity)).mp h₁))

theorem ClassicalInputs.gaussian_dissipation (a : InitialBounds) (b : LandauBounds) :
    ∃ A > (0 : ℝ), ∃ d > (0 : ℝ), ∀ u, ClassicalInputs a b u →
      ∀ t, 0 < t → ∀ R : ℝ, 0 < R →
      d / R ^ 3 * (velocityEntropy (u t) maxwellian - A * exp (-d * R ^ 2)) ≤
        landauEntropyDissipation (u t) := by
  obtain ⟨C,hC,hI⟩ := ClassicalInputs.entropy_le_fisher a b
  obtain ⟨c,hc,hP⟩ := continuum_coercivity a b
  obtain ⟨A,hA,r,hr,hT⟩ := dissipation_cutoff a b
  have hd : 0 < min (c / (16 * C)) r := by positivity
  refine ⟨C / c * A,by positivity,_,hd,?_⟩
  intro u h t ht R hR
  obtain ⟨_,hi,hp⟩ := hP u h t ht
  exact dissipation_algebra hC hc hA hR
    (landauEntropyDissipation_nonneg fun v => (h.pos t ht.le v).le) hd
    (min_le_left _ _) (min_le_right _ _) (hI u h t ht) hp (hT u h t ht hi R hR)

theorem ClassicalInputs.relaxation (a : InitialBounds) (b : LandauBounds) :
    ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∀ u, ClassicalInputs a b u →
      EquilibriumRelaxation D d (fun t => velocityEntropy (u t) maxwellian) := by
  obtain ⟨l,hl,L,hL,hp⟩ := ClassicalInputs.profiles a b
  obtain ⟨A,_,d,hd,hD⟩ := ClassicalInputs.gaussian_dissipation a b
  obtain ⟨D,hC,hr⟩ := equilibriumRelaxation_of_gaussian (A := A) hl hL hd
  refine ⟨D,hC,d,hd,?_⟩
  intro u h
  have hi := h.entropy_identity
  refine hr u (hp _ h 0 le_rfl)
    (continuousOn_velocityEntropy hl hL (hp _ h) (ae_of_all _ h.time_continuous))
    (fun t ht => (hi t ht).2.differentiableAt) ?_
  intro t ht R hR
  rw [(hi t ht).2.deriv,neg_mul]
  exact neg_le_neg (hD u h t ht R hR)

end FengWangKac
