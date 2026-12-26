import FengWangKac.SectionSixComparison

/-!
# Product logarithmic pairings in the proof of Lemma 6.1

The change of reference splits into an identity for finite entropies
and the Donsker–Varadhan bound for a logarithmic likelihood ratio.
The product moment factors exactly, so the correction is the
one-particle Rényi divergence. All statements allow the particle
density to vanish.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.SectionSix

variable {n : ℕ} {r : ℝ} {f g : Velocity → ℝ} {F : Configuration n → ℝ}

/-- The one-particle integral in the notation of Lemma 6.1. -/
theorem renyi_formula (hf : PositiveDensity f) (hg : PositiveDensity g) (r : ℝ) :
    renyiDivergence r f g =
      1 / r * log (∫ v, (f v) ^ (1+r) * (g v) ^ (-r)) := by
  simp only [renyiDivergence,renyiMoment,renyiIntegrand_eq hf hg,div_eq_inv_mul,mul_one]

def pairing (F : Configuration n → ℝ) (f g : Velocity → ℝ) (V : Configuration n) :=
  F V * log (tensorDensity f V / tensorDensity g V)

def tiltedProduct (r : ℝ) (f g : Velocity → ℝ) (V : Configuration n) :=
  tensorDensity f V * (tensorDensity f V / tensorDensity g V) ^ r

theorem tiltedProduct_eq (hf : PositiveDensity f) (hg : PositiveDensity g) (r : ℝ) :
    tiltedProduct (n := n) r f g = tensorDensity (renyiIntegrand r f g) := by
  funext V
  rw [tiltedProduct,tensorDensity_renyiIntegrand hf hg,
    Real.rpow_def_of_pos (div_pos (tensorDensity_pos hf.pos V) (tensorDensity_pos hg.pos V)),
    mul_comm (log _) r]

/-- Identities and estimates for one change of reference. -/
structure ReferenceEstimate (r : ℝ) (F : Configuration n → ℝ) (f g : Velocity → ℝ) : Prop where
  integrable : Integrable (pairing F f g)
  tilt : Integrable (tiltedProduct (n := n) r f g)
  split : normalizedEntropy F (tensorDensity g) =
    normalizedEntropy F (tensorDensity f) + (1 / n) * (∫ V, pairing F f g V)
  variational : (1 / n) * (∫ V, pairing F f g V) ≤
    (1 / r) * normalizedEntropy F (tensorDensity f) +
      (1 / (n * r)) * log (∫ V : Configuration n, tiltedProduct r f g V)
  factor : (1 / (n * r)) * log (∫ V : Configuration n, tiltedProduct r f g V) =
    renyiDivergence r f g

theorem reference (hn : 0 < n) (hr : 0 < r)
    (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hi : Integrable (renyiIntegrand r f g)) (hF : EntropyPair F (tensorDensity f)) :
    ReferenceEstimate r F f g := by
  obtain ⟨hG,hcompare⟩ := entropy_change_of_reference hn hr hf hg hi hF
  have he : pairing F f g = entropyDensity F (tensorDensity g) -
      entropyDensity F (tensorDensity f) := by
    funext V
    by_cases h : F V = 0
    · simp [pairing,entropyDensity,h]
    simp only [pairing,Pi.sub_apply,entropyDensity,
      log_div h (tensorDensity_pos hg.pos V).ne',log_div h (tensorDensity_pos hf.pos V).ne',
      log_div (tensorDensity_pos hf.pos V).ne' (tensorDensity_pos hg.pos V).ne']
    ring
  have hs : normalizedEntropy F (tensorDensity g) =
      normalizedEntropy F (tensorDensity f) + (1 / n) * (∫ V, pairing F f g V) := by
    rw [he,integral_sub' hG.integrable hF.integrable]
    unfold normalizedEntropy
    ring
  have ht : (1 / (n * r)) * log (∫ V : Configuration n, tiltedProduct r f g V) =
      renyiDivergence r f g := by
    have hn' : 0 < (n:ℝ) := by positivity
    rw [tiltedProduct_eq hf hg,integral_tensorDensity,log_pow,renyiDivergence,renyiMoment]
    field_simp
  refine ⟨he.symm ▸ hG.integrable.sub hF.integrable,?_,hs,?_,ht⟩
  · rw [tiltedProduct_eq hf hg]
    exact tensorDensity_integrable hi
  · rw [ht]
    linarith only [hs,hcompare]

variable {u : ℝ → Velocity → ℝ} {P : ℝ → Configuration n → ℝ}
  {A d B C c : ℝ}

/-- The pairing and variational bound at both times of Lemma 6.1. -/
theorem ParticleComparison.references (h : ParticleComparison r C c u P)
    (he : EquilibriumBounds A d r B u) (hn : 0 < n) (hr : 0 < r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ReferenceEstimate r (P s) (u s) maxwellian ∧
      ReferenceEstimate r (P t) maxwellian (u t) := by
  have hm : PositiveDensity maxwellian := ⟨maxwellian_pos,integral_maxwellian⟩
  exact ⟨reference hn hr (he.positive s hs) hm (he.integrable s hs).1 (h.finite s hs),
    reference hn hr hm (he.positive t ht) (he.integrable t ht).2 (h.stationary t ht)⟩

end FengWangKac.SectionSix
