import FengWangKac.TruncatedGroundStateCutoff
import FengWangKac.TruncatedGroundStateVariance

/-!
# Weighted Fisher information and entropy with polynomial tails

The coefficient in the entropy inequality depends only on the
pointwise upper bound of the density. No Gaussian tail estimate,
lower bound, or bound on the score enters it. The drift estimate for
the Gaussian Dirichlet form reduces the power of the radius to three.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace

namespace FengWangKac
open GroundState

namespace TruncatedGroundState

variable {f : Velocity → ℝ} {K R B : ℝ} {k : ℕ}

private theorem localized_integrable (h : PositiveDensity f)
    (hc : ContDiff ℝ 1 f) (R : ℝ) :
    Integrable (fun v => localized R f v ^ 2 * maxwellian v) := by
  refine h.integrable.mono'
    (((localized_smooth h hc R).continuous.pow 2).mul continuous_maxwellian).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (maxwellian_pos _).le)]
  exact localized_square h R v

private theorem integrated_dirichlet (hk : 2 ≤ k) (hR : 0 < R) (h : PositiveDensity f)
    (hc : ContDiff ℝ 1 f) (hb : ∀ v, ‖fderiv ℝ (fluxCutoff R) v‖ ≤ B)
    (hm : Integrable (fun v => bracket v ^ k * f v)) (hi : Integrable (weightedFisher f)) :
    Integrable (dirichlet (localized R f)) ∧
    (∫ v, dirichlet (localized R f) v) ≤
      4 * R ^ 3 * (∫ v, weightedFisher f v) +
        2 * B ^ 2 * ((1 / R ^ (k-2)) * ∫ v, bracket v ^ k * f v) := by
  have hg : Continuous (gradient (localized R f)) :=
    (toDual ℝ Velocity).symm.continuous.comp
      ((localized_smooth h hc R).continuous_fderiv le_rfl)
  have hu := dirichlet_bound hk hR h hc hb
  have h₁ := hi.const_mul (4 * R ^ 3)
  have h₂ := (hm.const_mul (1 / R ^ (k-2))).const_mul (2 * B ^ 2)
  have hd : Integrable (dirichlet (localized R f)) := by
    refine (h₁.add'' h₂).mono' ((hg.norm.pow 2).mul continuous_maxwellian).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (dirichlet_nonneg _ _)]
    exact hu v
  refine ⟨hd, (integral_mono hd (h₁.add'' h₂) hu).trans_eq ?_⟩
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_const_mul]

private theorem integrated_deviation (hk : 2 ≤ k) (hR : 0 < R) (h : PositiveDensity f)
    (hc : ContDiff ℝ 1 f) (hb : ∀ v, ‖fderiv ℝ (fluxCutoff R) v‖ ≤ B)
    (hm : Integrable (fun v => bracket v ^ k * f v)) (hi : Integrable (weightedFisher f)) :
    (∫ v, bracket v ^ 2 * deviation (groundState f) v) ≤
      4 * poincareCost * R ^ 3 * (∫ v, weightedFisher f v) +
        (8 + 2 * B ^ 2 * poincareCost) * ((1 / R ^ (k-2)) * ∫ v, bracket v ^ k * f v) := by
  have hj := localized_integrable h hc R
  have hs := localized_smooth h hc R
  have he := second_moment h hk hm
  have hw := weighted_integrable he hs.continuous (localized_nonneg h R) (localized_square h R)
  have ht := weighted_integrable he (smooth hc h.pos).continuous (fun v => (pos h.pos v).le)
    (fun v => (square h.pos v).le)
  have hx := (integral_mono hj h.integrable (localized_square h R)).trans_eq h.mass
  have hy := hm.const_mul (1 / R ^ (k-2))
  have hl := integral_mono (h.integrable.sub' hj) hy (deficit_bound hk hR h)
  rw [integral_sub h.integrable hj, h.mass, integral_const_mul] at hl
  have hu := integral_mono ht (hw.add'' hy) (deviation_bound hk hR h)
  rw [integral_add hw hy, integral_const_mul] at hu
  obtain ⟨hd,hu'⟩ := integrated_dirichlet hk hR h hc hb hm hi
  have hz := weighted_deficit hs (localized_nonneg h R) hj hx hw hd
  linarith only [hu, hl, hz, mul_le_mul_of_nonneg_left hu' poincareCost_pos.le]

end TruncatedGroundState

open TruncatedGroundState

/-- A linear score bound at the time of observation suffices for the
weighted Fisher integrability assumption. Its constant is unrestricted. -/
theorem PositiveDensity.integrable_weighted_fisher {f : Velocity → ℝ} {G : ℝ}
    (h : PositiveDensity f) (hc : ContDiff ℝ 1 f)
    (hs : ∀ v, ‖logGradient f v‖ ≤ G * bracket v) :
    Integrable (fun v => ‖maxwellianScore f v‖ ^ 2 / bracket v ^ 3 * f v) := by
  have hl : ContDiff ℝ 1 (logDensity f) := hc.log fun v => (h.pos v).ne'
  have hh : Continuous (logGradient f) :=
    (toDual ℝ Velocity).symm.continuous.comp (hl.continuous_fderiv le_rfl)
  have hm : Continuous bracket := by unfold bracket; fun_prop
  simp_rw [maxwellianScore, logGradient_maxwellian_ratio (hc.differentiable le_rfl) h.pos]
  refine (h.integrable.const_mul ((G+1)^2)).mono'
    ((((hh.add continuous_id).norm.pow 2).div (hm.pow 3)
      (fun v => pow_ne_zero _ (bracket_pos v).ne')).mul hc.continuous).aestronglyMeasurable ?_
  filter_upwards with v
  have hv := bracket_pos v
  have hp := h.pos v
  rw [Real.norm_of_nonneg (by positivity)]
  have hu : ‖logGradient f v + v‖ ≤ (G+1) * bracket v := by
    rw [add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add (hs v) (norm_le_bracket v))
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) hp.le
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (bracket_ge_one v) (by decide)) (sq_nonneg _)

/-- The cubic version of the truncated entropy estimate. The bound is
uniform in the moment order, radius, and density. -/
theorem entropy_le_truncated_fisher_cubic (K : ℝ) (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ (k : ℕ), 2 ≤ k → ∀ f : Velocity → ℝ,
      PositiveDensity f → ContDiff ℝ 1 f → (∀ v, f v ≤ K) →
      Integrable (fun v => bracket v ^ k * f v) →
      Integrable (fun v => ‖maxwellianScore f v‖ ^ 2 / bracket v ^ 3 * f v) →
      ∀ R : ℝ, 0 < R → velocityEntropy f maxwellian ≤
        C * R ^ 3 * (∫ v, ‖maxwellianScore f v‖ ^ 2 / bracket v ^ 3 * f v) +
        C / R ^ (k-2) * (∫ v, bracket v ^ k * f v) := by
  obtain ⟨B,_,hb⟩ := fluxCutoff_uniform
  have hp := poincareCost_pos
  have he := entropyCost_pos hK
  let C := max (4 * poincareCost) (8 + 2 * B ^ 2 * poincareCost)
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 4 * poincareCost) (le_max_left _ _)
  refine ⟨entropyCost K * C, mul_pos he hC, ?_⟩
  intro k hk f h hc hu hm hi R hR
  have h₁ := (TruncatedGroundState.entropy_le_weighted hK h hc hu (second_moment h hk hm)).2
  have h₂ := integrated_deviation hk hR h hc (hb R hR) hm hi
  have hv : 0 ≤ ∫ v, weightedFisher f v := integral_nonneg (weightedFisher_nonneg h)
  have hw : 0 ≤ ∫ v, bracket v ^ k * f v :=
    integral_nonneg fun v => mul_nonneg (pow_nonneg (bracket_pos _).le _) (h.pos _).le
  have hw' : 0 ≤ (1 / R ^ (k-2)) * ∫ v, bracket v ^ k * f v := by positivity
  have l₁ : 4 * poincareCost ≤ C := le_max_left _ _
  have l₂ : 8 + 2 * B ^ 2 * poincareCost ≤ C := le_max_right _ _
  have h₃ := h₂.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l₁ (pow_nonneg hR.le 3)) hv)
    (mul_le_mul_of_nonneg_right l₂ hw'))
  refine (h₁.trans (mul_le_mul_of_nonneg_left h₃ he.le)).trans_eq ?_
  unfold weightedFisher
  ring

/-- Fifth-power formulation for radii at least one. -/
theorem entropy_le_truncated_fisher (K : ℝ) (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ (k : ℕ), 2 ≤ k → ∀ f : Velocity → ℝ,
      PositiveDensity f → ContDiff ℝ 1 f → (∀ v, f v ≤ K) →
      Integrable (fun v => bracket v ^ k * f v) →
      Integrable (fun v => ‖maxwellianScore f v‖ ^ 2 / bracket v ^ 3 * f v) →
      ∀ R : ℝ, 1 ≤ R → velocityEntropy f maxwellian ≤
        C * R ^ 5 * (∫ v, ‖maxwellianScore f v‖ ^ 2 / bracket v ^ 3 * f v) +
        C / R ^ (k-2) * (1 + ∫ v, bracket v ^ k * f v) := by
  obtain ⟨C,hC,hb⟩ := entropy_le_truncated_fisher_cubic K hK
  refine ⟨C,hC, ?_⟩
  intro k hk f h hc hu hm hi R hR
  have hr := zero_lt_one.trans_le hR
  have hv : 0 ≤ ∫ v, weightedFisher f v := integral_nonneg (weightedFisher_nonneg h)
  refine (hb k hk f h hc hu hm hi R hr).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide)) hC.le) hv
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

end FengWangKac
