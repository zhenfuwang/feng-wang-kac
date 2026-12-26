import FengWangKac.MaxwellianEntropy

/-!
# A uniform entropy bound without relaxation

Two changes of reference and contraction against the Maxwellian give a
constant upper bound, independent of time and particle count. This is
useful for N = 1 in the finite-time estimate of Theorem 1.3, since the
velocity cutoff used for N ≥ 2 vanishes at N = 1.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {l L : ℝ} {f₀ f g : Velocity → ℝ} {F : Configuration N → ℝ}

/-- An upper bound for either Rényi divergence using common Gaussian constants. -/
theorem renyiDivergence_le_of_gaussian (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hg : GaussianProfile l L g) :
    renyiDivergence (renyiIncrement l L) f g ≤ gaussianEntropyBound l L := by
  have hr := renyiIncrement_pos hl hL
  have hs : renyiIncrement l L * L ≤ l / 2 := by
    have h : renyiIncrement l L ≤ l / (4 * L) := min_le_right _ _
    linarith only [hl, (le_div_iff₀ (by positivity : 0 < 4 * L)).mp h]
  obtain ⟨hi, hb⟩ := renyiMoment_of_gaussian hl hL hr.le hs hf hg
  have hm := renyiMoment_one_le hr hf.toPositiveDensity hg.toPositiveDensity hi
  exact div_le_div_of_nonneg_right ((log_le_self (zero_le_one.trans hm)).trans hb) hr.le

/-- Common Gaussian constants for the initial and current profiles and
the standard Maxwellian. -/
def ceilingLower (l : ℝ) := min l (min maxwellianScale⁻¹ (1 / 2))

def ceilingUpper (L : ℝ) := max L (max maxwellianScale⁻¹ (1 / 2))

private theorem ceilingLower_pos (hl : 0 < l) : 0 < ceilingLower l := by
  have := maxwellianScale_pos
  unfold ceilingLower
  positivity

private theorem ceilingUpper_pos (hL : 0 < L) : 0 < ceilingUpper L :=
  hL.trans_le (le_max_left _ _)

private theorem ceiling_maxwellian (hl : 0 < l) (hL : 0 < L) :
    GaussianProfile (ceilingLower l) (ceilingUpper L) maxwellian := by
  have hlm : ceilingLower l ≤ maxwellianScale⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hlu : ceilingLower l ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hLm : maxwellianScale⁻¹ ≤ ceilingUpper L := (le_max_left _ _).trans (le_max_right _ _)
  have hLu : 1 / 2 ≤ ceilingUpper L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨maxwellian_pos, integral_maxwellian⟩, ?_, ?_⟩
  · filter_upwards with v
    exact mul_le_mul hlm (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hLu) (sq_nonneg _))) (exp_pos _).le
      ((ceilingLower_pos hl).le.trans hlm)
  · filter_upwards with v
    exact mul_le_mul hLm (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hlu) (sq_nonneg _))) (exp_pos _).le
      (ceilingUpper_pos hL).le

/-- An explicit time-independent bound depending only on the Gaussian
constants. The extra factor arises when changing back from the Maxwellian. -/
def entropyCeiling (l L : ℝ) : ℝ :=
  (2 + 1 / renyiIncrement (ceilingLower l) (ceilingUpper L)) *
    gaussianEntropyBound (ceilingLower l) (ceilingUpper L)

theorem entropyCeiling_pos (hl : 0 < l) (hL : 0 < L) : 0 < entropyCeiling l L := by
  have hr := renyiIncrement_pos (ceilingLower_pos hl) (ceilingUpper_pos hL)
  exact mul_pos (by positivity) (gaussianEntropyBound_pos (ceilingLower_pos hl) (ceilingUpper_pos hL))

/-- Contraction from the initial tensor product suffices at any positive
particle count. No equilibrium dissipation estimate is needed. -/
theorem normalizedEntropy_le_ceiling (hN : 0 < N) (hl : 0 < l) (hL : 0 < L)
    (hf₀ : GaussianProfile l L f₀) (hf : GaussianProfile l L f)
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V) (hm : (∫ V, F V) = 1)
    (hcontract : MaxwellianEntropyContraction (tensorDensity f₀) F) :
    normalizedEntropy F (tensorDensity f) ≤ entropyCeiling l L := by
  have hlo := ceilingLower_pos hl
  have hhi := ceilingUpper_pos hL
  have hM := ceiling_maxwellian hl hL
  have h₀ := hf₀.weaken hlo hL (min_le_left _ _) (le_max_left L (max maxwellianScale⁻¹ (1 / 2)))
  have ht := hf.weaken hlo hL (min_le_left _ _) (le_max_left L (max maxwellianScale⁻¹ (1 / 2)))
  have hr := renyiIncrement_pos hlo hhi
  have hinit := gaussian_entropy_pair N hN hlo hhi h₀ h₀
  have hM₀ := gaussian_entropy_pair N hN hlo hhi h₀ hM
  have hMt : EntropyPair F (tensorDensity maxwellian) :=
    ⟨hF, hM₀.pos, hm, hM₀.reference_mass, (hcontract hM₀.integrable).1⟩
  have h := renyi_entropy_comparison hN hr hr h₀.toPositiveDensity ht.toPositiveDensity
    hM.toPositiveDensity (renyiIntegrable hlo hhi h₀ hM) (renyiIntegrable hlo hhi hM ht)
    hinit hMt (hcontract hM₀.integrable).2
  rw [normalizedEntropy_self, mul_zero, zero_add] at h
  refine h.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (renyiDivergence_le_of_gaussian hlo hhi h₀ hM) (by positivity))
    (renyiDivergence_le_of_gaussian hlo hhi hM ht)).trans_eq ?_)
  unfold entropyCeiling
  ring

/-- Extend a rate proved with a strictly positive cutoff to all N ≥ 1.
At N = 1 the displayed rate is just the enlarged constant. -/
theorem finiteTime_of_entropyCeiling {H C t : ℝ} (hN : 0 < N) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hbound : H ≤ entropyCeiling l L)
    (hfinite : 2 ≤ N → H ≤ C / N * exp (C * t * √(log N))) :
    H ≤ max C (entropyCeiling l L) / N *
      exp (max C (entropyCeiling l L) * t * √(log N)) := by
  rcases (show N = 1 ∨ 2 ≤ N by omega) with rfl | hn
  · simpa using hbound.trans (le_max_right C _)
  · exact (hfinite hn).trans (mul_le_mul
      (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ht) (sqrt_nonneg _)))
      (exp_pos _).le (div_nonneg (hC.trans (le_max_left _ _)) (Nat.cast_nonneg _)))

end FengWangKac
