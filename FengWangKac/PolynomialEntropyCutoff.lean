import FengWangKac.PolynomialEntropyWeighted

/-!
# Localized Gaussian comparison for a polynomial density bound

The two cutoff errors are controlled by the same moment tail. Applying
the Gaussian estimate to the localized square root costs the cube of
the radius. The fifth-power version is convenient for entropy decay.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace

namespace FengWangKac.PolynomialEntropy
open GroundState TruncatedGroundState

variable {P B R : ℝ} {k : ℕ} {f : Velocity → ℝ}

/-- Integrated weighted deviation with no global pointwise assumption
on the density. -/
theorem deviation_estimate (hk : 2 ≤ k) (hR : 0 < R) (h : PositiveDensity f)
    (hc : ContDiff ℝ 1 f) (hb : ∀ v, ‖fderiv ℝ (fluxCutoff R) v‖ ≤ B)
    (hm : Integrable (fun v => bracket v ^ k * f v)) (hi : Integrable (weightedFisher f)) :
    (∫ v, bracket v ^ 2 * deviation (groundState f) v) ≤
      4 * poincareCost * R ^ 3 * (∫ v, weightedFisher f v) +
        (8 + 2 * B ^ 2 * poincareCost) * ((1 / R ^ (k-2)) * ∫ v, bracket v ^ k * f v) := by
  have hs := localized_smooth h hc R
  have hg : Continuous (gradient (localized R f)) :=
    (toDual ℝ Velocity).symm.continuous.comp (hs.continuous_fderiv le_rfl)
  have h₁ := hi.const_mul (4 * R ^ 3)
  have ht := hm.const_mul (1 / R ^ (k-2))
  have h₂ := ht.const_mul (2 * B ^ 2)
  have hd : Integrable (dirichlet (localized R f)) := by
    refine (h₁.add'' h₂).mono' ((hg.norm.pow 2).mul continuous_maxwellian).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (dirichlet_nonneg _ _)]
    exact dirichlet_bound hk hR h hc hb v
  have hx := integral_mono hd (h₁.add'' h₂) (dirichlet_bound hk hR h hc hb)
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul] at hx
  have hj : Integrable (fun v => localized R f v ^ 2 * maxwellian v) := by
    refine h.integrable.mono'
      ((hs.continuous.pow 2).mul continuous_maxwellian).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (maxwellian_pos _).le)]
    exact localized_square h R v
  have he := second_moment h hk hm
  have hw := TruncatedGroundState.weighted_integrable he hs.continuous
    (localized_nonneg h R) (localized_square h R)
  have hf := TruncatedGroundState.weighted_integrable he (smooth hc h.pos).continuous
    (fun v => (pos h.pos v).le) (fun v => (square h.pos v).le)
  have hz := weighted_deficit hs (localized_nonneg h R) hj
    ((integral_mono hj h.integrable (localized_square h R)).trans_eq h.mass) hw hd
  have hl := integral_mono (h.integrable.sub' hj) ht (deficit_bound hk hR h)
  have hu := integral_mono hf (hw.add'' ht) (deviation_bound hk hR h)
  rw [integral_sub h.integrable hj,h.mass,integral_const_mul] at hl
  rw [integral_add hw ht,integral_const_mul] at hu
  linarith only [hu,hl,hz,mul_le_mul_of_nonneg_left hx poincareCost_pos.le]

theorem truncated_fisher (hp : 0 < P) :
    ∃ C > (0 : ℝ), ∀ {k : ℕ}, 2 ≤ k → ∀ f : Velocity → ℝ,
      PositiveDensity f → ContDiff ℝ 1 f → (∀ v, f v ≤ P * bracket v ^ 6) →
      Integrable (fun v => f v * log (f v / maxwellian v)) →
      Integrable (fun v => bracket v ^ k * f v) → Integrable (weightedFisher f) →
      ∀ R : ℝ, 1 ≤ R → velocityEntropy f maxwellian ≤
        C * R ^ 5 * (∫ v, weightedFisher f v) +
        C / R ^ (k-2) * (1 + ∫ v, bracket v ^ k * f v) := by
  obtain ⟨B,_,hb⟩ := fluxCutoff_uniform
  have hp' := poincareCost_pos
  have he := cost_pos hp
  let C := max (4 * poincareCost) (8 + 2 * B ^ 2 * poincareCost)
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 4 * poincareCost) (le_max_left _ _)
  refine ⟨cost P * C, mul_pos he hC, ?_⟩
  intro k hk f h hc hu hi hm hw R hR
  have hr := zero_lt_one.trans_le hR
  have h₁ := entropy_weighted hp h hc hu hi (second_moment h hk hm)
  have h₂ := deviation_estimate hk hr h hc (hb R hr) hm hw
  have hv : 0 ≤ ∫ v, weightedFisher f v := integral_nonneg (weightedFisher_nonneg h)
  have hx : 0 ≤ ∫ v, bracket v ^ k * f v :=
    integral_nonneg fun v => mul_nonneg (pow_nonneg (bracket_pos _).le _) (h.pos _).le
  have h₃ : 4 * poincareCost * R ^ 3 ≤ C * R ^ 5 :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hR (by decide)) (by positivity) hC.le
  have h₄ : (8 + 2 * B ^ 2 * poincareCost) * ((1 / R ^ (k-2)) * ∫ v, bracket v ^ k * f v) ≤
      C * ((1 / R ^ (k-2)) * (1 + ∫ v, bracket v ^ k * f v)) :=
    mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (by positivity)) (by positivity) hC.le
  have h₅ := h₂.trans (add_le_add (mul_le_mul_of_nonneg_right h₃ hv) h₄)
  exact (h₁.trans (mul_le_mul_of_nonneg_left h₅ he.le)).trans_eq (by ring)

end FengWangKac.PolynomialEntropy
