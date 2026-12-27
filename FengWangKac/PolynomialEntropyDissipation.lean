import FengWangKac.PolynomialEntropyCutoff
import FengWangKac.EntropyCoercivity
import FengWangKac.WeightedContinuumFisher
import FengWangKac.LocalLandauCentering
import FengWangKac.MaxwellianEntropy
import FengWangKac.MomentEntropyDecayInterpolation

/-!
# Entropy-controlled weighted Fisher information

The entropy balance and the initial value fix a common entropy ceiling
on the entire trajectory. This is enough for both covariance estimates
in the mixed moment argument. The polynomial pointwise bound enters
only the conversion from entropy to the truncated Dirichlet form.
-/

noncomputable section
open MeasureTheory Real Metric Set

namespace FengWangKac.LocalLandauInputs
open TruncatedGroundState

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ}

theorem entropy_antitone (h : LocalLandauInputs a u) :
    AntitoneOn (fun t => velocityEntropy (u t) maxwellian) (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t => -landauEntropyDissipation (u t)) (convex_Ici _) h.entropy_continuous
  · intro t ht
    rw [interior_Ici] at ht
    exact (h.entropy_identity t ht).2.hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact neg_nonpos.mpr (landauEntropyDissipation_nonneg
      (fun v => (h.pos t (le_of_lt ht) v).le))

theorem entropy_le_initial (h : LocalLandauInputs a u) (t : ℝ) (ht : 0 ≤ t) :
    velocityEntropy (u t) maxwellian ≤ a.H₀ + log maxwellianScale + 3/2 :=
  (h.entropy_antitone left_mem_Ici ht ht).trans_eq h.initial.velocityEntropy_maxwellian

theorem weighted_fisher_of_entropy_basic (H : ℝ) :
    ∃ B > (0 : ℝ), ∀ {a : InitialBounds}, a.H₀ ≤ H →
      ∀ u, LocalLandauInputs a u → ∀ t, 0 < t →
      Integrable (fun v => bracket v ^ 5 * u t v) →
      1 ≤ (∫ v, bracket v ^ 5 * u t v) →
      Integrable (weightedFisher (u t)) →
      (∫ v, weightedFisher (u t) v) ≤
        B * (∫ v, bracket v ^ 5 * u t v)^2 * landauEntropyDissipation (u t) := by
  let D := H + log maxwellianScale + 3/2
  obtain ⟨c₁,h₁,hcov⟩ := entropy_covariance_lower D
  obtain ⟨c₂,h₂,hcross⟩ := entropy_cross_lower D
  let c := min c₁ c₂
  have hc : 0 < c := lt_min h₁ h₂
  refine ⟨(64*c^2+32) / c^4,by positivity,?_⟩
  intro a heq u h t ht hi hm hw
  have hf := h.positiveDensity t ht.le
  have hd := (h.space t ht).differentiable (by norm_num)
  have hz := h.continuum_centered ht
  obtain ⟨_,hD⟩ := h.continuum_data ht
  have ha := hD.mixed_centered hd (logGradient_maxwellian_ratio hd hf.pos) hz.velocity
  have he := h.energy t ht.le
  have hs := h.entropy_integrable t ht.le
  have hp : velocityEntropy (u t) maxwellian ≤ D :=
    (h.entropy_le_initial t ht.le).trans (by unfold D; gcongr)
  refine hD.weighted_fisher hz ha hi (h.dissipation_integrable ht) hw hf rfl hm hc ?_ ?_
  · intro T
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (hcov (u t) hf hD.density he hs hp T)
  · intro x
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (hcross (u t) hf hD.density he hs hp x)

theorem polynomial_cutoff_basic (H : ℝ) {P : ℝ} (hP : 0 < P) :
    ∃ A > (0 : ℝ), ∀ {a : InitialBounds}, a.H₀ ≤ H →
      ∀ u, LocalLandauInputs a u →
      ∀ t : ℝ, 0 < t → (∀ v, u t v ≤ P * bracket v ^ 6) →
      Integrable (fun v => bracket v ^ 100 * u t v) →
      ∀ R : ℝ, 1 ≤ R → velocityEntropy (u t) maxwellian ≤
        A * R^5 * (∫ v, bracket v ^ 5 * u t v)^2 * landauEntropyDissipation (u t) +
        A / R^98 * (1 + ∫ v, bracket v ^ 100 * u t v) := by
  obtain ⟨C,hC,hc⟩ := PolynomialEntropy.truncated_fisher hP
  obtain ⟨B,hB,hb⟩ := weighted_fisher_of_entropy_basic H
  refine ⟨C * B + C,by positivity,?_⟩
  intro a heq u h t ht hu hi R hR
  have hr := zero_lt_one.trans_le hR
  have hf := h.positiveDensity t ht.le
  obtain ⟨hj,hm,_⟩ := moment5_of_moment100 hf hi
  obtain ⟨_,_,_,_,G,_,hn⟩ := h.nearby t ht
  have hg := (hn t (mem_ball_self ht)).2.1.gradient
  have hs : ContDiff ℝ 1 (u t) := (h.space t ht).of_le (by norm_num)
  have hw := hf.integrable_weighted_fisher hs hg
  have he := hb heq u h t ht hj hm hw
  refine (hc (by decide : 2 ≤ 100) (u t) hf hs hu (h.entropy_integrable t ht.le) hi hw R hR).trans
    (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C * R^5)).trans ?_
    have hd := landauEntropyDissipation_nonneg (fun v => (hf.pos v).le)
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hC.le
      (pow_nonneg hr.le 5)) (sq_nonneg (∫ v, bracket v ^ 5 * u t v))) hd]
  · have hn' : 0 ≤ ∫ v, bracket v ^ 100 * u t v :=
      integral_nonneg fun v => mul_nonneg (pow_nonneg (bracket_pos v).le _) (hf.pos v).le
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg hC.le hB.le)) (by positivity)) (by positivity)

theorem weighted_fisher_of_entropy (a : InitialBounds) :
    ∃ B > (0 : ℝ), ∀ u, LocalLandauInputs a u → ∀ t, 0 < t →
      Integrable (fun v => bracket v ^ 5 * u t v) →
      1 ≤ (∫ v, bracket v ^ 5 * u t v) →
      Integrable (weightedFisher (u t)) →
      (∫ v, weightedFisher (u t) v) ≤
        B * (∫ v, bracket v ^ 5 * u t v)^2 * landauEntropyDissipation (u t) := by
  obtain ⟨B,hB,h⟩ := weighted_fisher_of_entropy_basic a.H₀
  exact ⟨B,hB,h (a := a) le_rfl⟩

theorem polynomial_cutoff (a : InitialBounds) {P : ℝ} (hP : 0 < P) :
    ∃ A > (0 : ℝ), ∀ u, LocalLandauInputs a u →
      ∀ t : ℝ, 0 < t → (∀ v, u t v ≤ P * bracket v ^ 6) →
      Integrable (fun v => bracket v ^ 100 * u t v) →
      ∀ R : ℝ, 1 ≤ R → velocityEntropy (u t) maxwellian ≤
        A * R^5 * (∫ v, bracket v ^ 5 * u t v)^2 * landauEntropyDissipation (u t) +
        A / R^98 * (1 + ∫ v, bracket v ^ 100 * u t v) := by
  obtain ⟨A,hA,h⟩ := polynomial_cutoff_basic a.H₀ hP
  exact ⟨A,hA,h (a := a) le_rfl⟩

end FengWangKac.LocalLandauInputs
