import FengWangKac.RenyiComparison
import FengWangKac.HighEnergy
import FengWangKac.Pinsker

/-!
# Comparison with the normalized Maxwellian

One-particle Pinsker is obtained by taking a single coordinate of the
product theorem. The Maxwellian and the Landau density can always be put
under common Gaussian bounds. This gives the time comparison of Lemma 6.2
from the one-particle dissipation inequality and contraction for the master
equation.
-/

noncomputable section
open Real MeasureTheory

namespace FengWangKac

variable {l L A c : ℝ} {f M : Velocity → ℝ}

/-- No separate integrability assumption on the target entropy is needed. -/
theorem gaussian_entropy_pair (N : ℕ) (hN : 0 < N) (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hM : GaussianProfile l L M) :
    EntropyPair (N := N) (tensorDensity f) (tensorDensity M) := by
  have hm : (∫ V : Configuration N, tensorDensity f V) = 1 := tensorDensity_mass_one hf.mass
  have hp : ∀ᵐ V : Configuration N ∂volume, 0 < tensorDensity f V :=
    ae_of_all _ (tensorDensity_pos hf.pos)
  have h : EntropyPair (N := N) (tensorDensity f) (tensorDensity f) := by
    refine ⟨hp.mono fun _ hv => hv.le, hp, hm, hm, ?_⟩
    have heq : entropyDensity (N := N) (tensorDensity f) (tensorDensity f) = 0 := by
      funext V
      simp [entropyDensity]
    rw [heq]
    exact integrable_zero _ _ _
  exact (entropy_change_of_reference hN (renyiIncrement_pos hl hL) hf.toPositiveDensity
    hM.toPositiveDensity (renyiIntegrable hl hL hf hM) h).1

theorem velocity_pinsker (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hM : GaussianProfile l L M) :
    velocityL1 f M ≤ √(2 * velocityEntropy f M) := by
  have heq (φ : Velocity → ℝ) : (∫ V : Configuration 1, φ (V 0)) = ∫ v, φ v := by
    simpa [tensorDensity] using integral_tensorDensity (N := 1) φ
  have h := (gaussian_entropy_pair 1 zero_lt_one hl hL hf hM).pinsker zero_lt_one
  unfold velocityL1 velocityEntropy
  rw [← heq (fun v => |f v - M v|), ← heq (fun v => f v * log (f v / M v))]
  simpa [normalizedEntropy, entropyDensity, tensorDensity] using h

/-- Enlarging the upper constant and reducing the lower constant preserves
the profile estimate. -/
theorem GaussianProfile.weaken {l' L' : ℝ} (hf : GaussianProfile l L f)
    (hl' : 0 < l') (hL : 0 < L) (hlow : l' ≤ l) (hhigh : L ≤ L') :
    GaussianProfile l' L' f := by
  refine ⟨hf.toPositiveDensity, ?_, ?_⟩
  · filter_upwards [hf.lower] with v hv
    exact (mul_le_mul hlow (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hhigh) (sq_nonneg _)))
      (exp_pos _).le (hl'.le.trans hlow)).trans hv
  · filter_upwards [hf.upper] with v hv
    exact hv.trans (mul_le_mul hhigh (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hlow) (sq_nonneg _)))
      (exp_pos _).le (hL.le.trans hhigh))

/-- Choose two uniform constants valid for the Maxwellian and all profiles. -/
theorem common_maxwellian_bounds (hl : 0 < l) (hL : 0 < L) :
    ∃ l' > (0 : ℝ), ∃ L' > (0 : ℝ), GaussianProfile l' L' maxwellian ∧
      ∀ f, GaussianProfile l L f → GaussianProfile l' L' f := by
  let l' := min l (min maxwellianScale⁻¹ (1 / 2))
  let L' := max L (max maxwellianScale⁻¹ (1 / 2))
  have hs := maxwellianScale_pos
  have hlo : 0 < l' := by unfold l'; positivity
  have hhi : 0 < L' := hL.trans_le (le_max_left _ _)
  have hlm : l' ≤ maxwellianScale⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hlu : l' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hLm : maxwellianScale⁻¹ ≤ L' := (le_max_left _ _).trans (le_max_right _ _)
  have hLu : 1 / 2 ≤ L' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨l', hlo, L', hhi, ⟨⟨maxwellian_pos, integral_maxwellian⟩, ?_, ?_⟩,
    fun _ hf => hf.weaken hlo hL (min_le_left _ _) (le_max_left _ _)⟩
  · filter_upwards with v
    exact mul_le_mul hlm (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hLu) (sq_nonneg _))) (exp_pos _).le
      (inv_pos.mpr hs).le
  · filter_upwards with v
    exact mul_le_mul hLm (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hlu) (sq_nonneg _))) (exp_pos _).le hhi.le

/-- Lemma 6.2 under the two dynamical hypotheses of its proof. The constants
are chosen before fixing either solution or the number of particles. -/
theorem maxwellian_entropy_comparison (hl : 0 < l) (hL : 0 < L) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ B > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {N : ℕ}, 0 < N →
      ∀ (F : ℝ → Configuration N → ℝ) (f : ℝ → Velocity → ℝ),
      (∀ t, 0 ≤ t → GaussianProfile l L (f t)) →
      (∀ t, 0 ≤ t → EntropyPair (F t) (tensorDensity (f t))) →
      (∀ s t, 0 ≤ s → s ≤ t → MaxwellianEntropyContraction (F s) (F t)) →
      EquilibriumRelaxation A c (fun t => velocityEntropy (f t) maxwellian) →
      ∀ s t, 0 ≤ s → s ≤ t →
        normalizedEntropy (F t) (tensorDensity (f t)) ≤
          B * normalizedEntropy (F s) (tensorDensity (f s)) + B * exp (-b * s ^ (2 / 5 : ℝ)) := by
  obtain ⟨l', hl', L', hL', hM, hcommon⟩ := common_maxwellian_bounds hl hL
  obtain ⟨B, hB, b, hb, hbound⟩ := entropy_comparison_of_relaxation hl' hL' hA hc
  refine ⟨B, hB, b, hb, ?_⟩
  intro N hN F f hf hF hcontract hrelax
  have hf' (t : ℝ) (ht : 0 ≤ t) := hcommon (f t) (hf t ht)
  refine hbound hN F f maxwellian hM hf' hF ?_ hrelax
    (fun t ht => velocity_pinsker hl' hL' (hf' t ht) hM)
  intro s t hs hst
  have hs' := (entropy_change_of_reference hN (renyiIncrement_pos hl' hL')
    (hf' s hs).toPositiveDensity hM.toPositiveDensity
      (renyiIntegrable hl' hL' (hf' s hs) hM) (hF s hs)).1
  exact (hcontract s t hs hst hs'.integrable).2

end FengWangKac
