import FengWangKac.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized relative entropy and energy localization

This file treats the finite, real-valued entropy of Section 1.3 and the
localization argument of Section 3.1 of Feng and Wang, arXiv:2612.05077v1.
The estimates require integrability and positivity of the reference density
almost everywhere. At zero particle density the integrand vanishes.
-/

noncomputable section

open MeasureTheory

namespace FengWangKac

variable {N : ℕ}

/-- The integrand in the normalized relative entropy. -/
def entropyDensity (F G : Configuration N → ℝ) (V : Configuration N) : ℝ :=
  F V * Real.log (F V / G V)

/-- Relative entropy per particle with respect to the product volume on configurations. -/
def normalizedEntropy (F G : Configuration N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∫ V, entropyDensity F G V

@[simp] theorem normalizedEntropy_self (F : Configuration N → ℝ) :
    normalizedEntropy F F = 0 := by
  simp [normalizedEntropy, entropyDensity]

private theorem sub_le_mul_log_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hy.le
  have h := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne', sub_mul (y / x), div_mul_cancel₀ _ hx.ne'] at h
  rw [Real.log_div hx.ne' hy.ne']
  linarith

/-- Gibbs' inequality for probability densities, allowing the first density to vanish. -/
theorem normalizedEntropy_nonneg {F G : Configuration N → ℝ}
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V) (hG : ∀ᵐ V ∂volume, 0 < G V)
    (iF : Integrable F) (iG : Integrable G) (iFG : Integrable (entropyDensity F G))
    (mF : ∫ V, F V = 1) (mG : ∫ V, G V = 1) :
    0 ≤ normalizedEntropy F G := by
  have h : (F - G) ≤ᵐ[volume] entropyDensity F G := by
    filter_upwards [hF, hG] with V hx hy
    exact sub_le_mul_log_div hx hy
  have hle := integral_mono_ae (iF.sub iG) iFG h
  rw [integral_sub' iF iG, mF, mG, sub_self] at hle
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hle

private theorem mul_log_div (x : ℝ) {y : ℝ} (hy : 0 < y) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.log_div hx hy.ne', mul_sub]

private theorem entropy_mix {p q x y z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) :
    (p * x + q * y) * Real.log ((p * x + q * y) / z) ≤
      p * (x * Real.log (x / z)) + q * (y * Real.log (y / z)) := by
  have h := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) hp hq hpq
  simp only [smul_eq_mul] at h
  rw [mul_log_div _ hz, mul_log_div _ hz, mul_log_div _ hz]
  linarith

/-- The first inequality in the branch transfer of Section 3.1. -/
theorem normalizedEntropy_convex {F F₁ F₂ G : Configuration N → ℝ} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hmix : ∀ᵐ V ∂volume, F V = p * F₁ V + q * F₂ V)
    (h₁ : ∀ᵐ V ∂volume, 0 ≤ F₁ V) (h₂ : ∀ᵐ V ∂volume, 0 ≤ F₂ V)
    (hG : ∀ᵐ V ∂volume, 0 < G V)
    (iF : Integrable (entropyDensity F G))
    (i₁ : Integrable (entropyDensity F₁ G)) (i₂ : Integrable (entropyDensity F₂ G)) :
    normalizedEntropy F G ≤ p * normalizedEntropy F₁ G + q * normalizedEntropy F₂ G := by
  have h : entropyDensity F G ≤ᵐ[volume]
      fun V => p * entropyDensity F₁ G V + q * entropyDensity F₂ G V := by
    filter_upwards [hmix, h₁, h₂, hG] with V he hx hy hz
    simp only [entropyDensity, he]
    exact entropy_mix hp hq hpq hx hy hz
  have hle := integral_mono_ae iF ((i₁.const_mul p).add (i₂.const_mul q)) h
  rw [integral_add' (i₁.const_mul p) (i₂.const_mul q), integral_const_mul,
    integral_const_mul] at hle
  unfold normalizedEntropy
  refine (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq ?_
  ring

/-- The density obtained by cutting off with `χ` and dividing by the retained mass `p`.
For the low-energy branch take `χ = Φ_N`, and for the other branch take `χ = 1 - Φ_N`. -/
def localizedDensity (χ F : Configuration N → ℝ) (p : ℝ) (V : Configuration N) : ℝ :=
  χ V * F V / p

theorem integral_localizedDensity {χ F : Configuration N → ℝ} {p : ℝ}
    (hp : 0 < p) (hmass : ∫ V, χ V * F V = p) :
    ∫ V, localizedDensity χ F p V = 1 := by
  unfold localizedDensity
  rw [integral_div, hmass, div_self hp.ne']

/-- For a smooth energy cutoff the two branches can overlap. Their weighted sum still
recovers the full density, so convexity gives the entropy estimate. -/
theorem normalizedEntropy_localized_le {χ F G : Configuration N → ℝ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hχ : ∀ᵐ V ∂volume, χ V ∈ Set.Icc (0 : ℝ) 1)
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V) (hG : ∀ᵐ V ∂volume, 0 < G V)
    (iF : Integrable (entropyDensity F G))
    (i₁ : Integrable (entropyDensity (localizedDensity χ F p) G))
    (i₂ : Integrable (entropyDensity (localizedDensity (1 - χ) F q) G)) :
    normalizedEntropy F G ≤ p * normalizedEntropy (localizedDensity χ F p) G +
      q * normalizedEntropy (localizedDensity (1 - χ) F q) G := by
  refine normalizedEntropy_convex hp.le hq.le hpq ?_ ?_ ?_ hG iF i₁ i₂
  · filter_upwards with V
    simp only [localizedDensity, Pi.sub_apply, Pi.one_apply, mul_div_cancel₀ _ hp.ne',
      mul_div_cancel₀ _ hq.ne']
    ring
  · filter_upwards [hχ, hF] with V hx hy
    exact div_nonneg (mul_nonneg hx.1 hy) hp.le
  · filter_upwards [hχ, hF] with V hx hy
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) hy) hq.le

/-- Initial low-energy estimate of Section 3.1, before inserting the energy tail bound.
In the paper the unlocalized initial density `F` is the tensor product of `f₀`. -/
theorem normalizedEntropy_localized_initial {χ F : Configuration N → ℝ} {p : ℝ}
    (hp : 0 < p) (hmass : ∫ V, χ V * F V = p)
    (hχ : ∀ᵐ V ∂volume, χ V ∈ Set.Icc (0 : ℝ) 1)
    (hF : ∀ᵐ V ∂volume, 0 < F V) (iF : Integrable F) :
    normalizedEntropy (localizedDensity χ F p) F ≤ -Real.log p / N := by
  have h : entropyDensity (localizedDensity χ F p) F ≤ᵐ[volume]
      fun V => localizedDensity χ F p V * (-Real.log p) := by
    filter_upwards [hχ, hF] with V hx hy
    have hu : 0 ≤ localizedDensity χ F p V :=
      div_nonneg (mul_nonneg hx.1 hy.le) hp.le
    unfold entropyDensity
    rcases hu.eq_or_lt with hu | hu
    · simp [← hu]
    apply mul_le_mul_of_nonneg_left _ hu.le
    rw [← Real.log_inv]
    apply Real.log_le_log (div_pos hu hy)
    rw [div_le_iff₀ hy, localizedDensity, div_eq_mul_inv, mul_comm p⁻¹]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hy.le hx.2) (inv_nonneg.mpr hp.le)
  have iχ : Integrable (localizedDensity χ F p) :=
    Integrable.of_integral_ne_zero ((integral_localizedDensity hp hmass).trans_ne one_ne_zero)
  have hlower : (localizedDensity χ F p - F) ≤ᵐ[volume]
      entropyDensity (localizedDensity χ F p) F := by
    filter_upwards [hχ, hF] with V hx hy
    exact sub_le_mul_log_div (div_nonneg (mul_nonneg hx.1 hy.le) hp.le) hy
  have hm : AEStronglyMeasurable (entropyDensity (localizedDensity χ F p) F) volume :=
    (iχ.aemeasurable.mul (iχ.aemeasurable.div iF.aemeasurable).log).aestronglyMeasurable
  have iH := integrable_of_le_of_le hm hlower h (iχ.sub iF) (iχ.mul_const (-Real.log p))
  have hle := integral_mono_ae iH (iχ.mul_const (-Real.log p)) h
  rw [integral_mul_const, integral_localizedDensity hp hmass, one_mul] at hle
  rw [normalizedEntropy, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The initial bound in Lemma 3.3 from the mass tail in Lemma 3.2.
The choice of threshold in the paper ensures `c ≥ 2`, so `1 ≤ c * N`
holds for every positive particle count. -/
theorem normalizedEntropy_localized_tensor {ξ : ℝ → ℝ} {f : Velocity → ℝ} {p c : ℝ}
    (hc : 1 ≤ c * N) (htail : 1 - p ≤ Real.exp (-c * N))
    (hmass : (∫ V : Configuration N, energyCutoff ξ V * tensorDensity f V) = p)
    (hξ : ∀ s, 0 ≤ s → ξ s ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ v, 0 < f v) (if₀ : Integrable f) :
    normalizedEntropy (N := N) (localizedDensity (energyCutoff ξ) (tensorDensity f) p)
      (tensorDensity f) ≤ 2 / N * Real.exp (-c * N) := by
  have hsmall : Real.exp (-c * N) ≤ 1 / 2 := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le zero_lt_two (by linarith [Real.add_one_le_exp (c * N)])
  have hhalf : 1 / 2 ≤ p := by linarith
  have hp : 0 < p := by linarith
  have hlog : -Real.log p ≤ 2 * Real.exp (-c * N) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv, ← one_div, div_sub_one hp.ne'] at h
    refine (h.trans (div_le_div₀ (Real.exp_pos _).le htail (by linarith) hhalf)).trans_eq ?_
    ring
  have hχ : ∀ᵐ V : Configuration N ∂volume, energyCutoff ξ V ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all _ fun V =>
      hξ _ (div_nonneg ((Nat.cast_nonneg N).trans (energy_ge_count V)) (Nat.cast_nonneg N))
  have hF : ∀ᵐ V : Configuration N ∂volume, 0 < tensorDensity f V :=
    ae_of_all _ (tensorDensity_pos hf)
  refine (normalizedEntropy_localized_initial hp hmass hχ hF
    (tensorDensity_integrable if₀)).trans ?_
  refine (div_le_div_of_nonneg_right hlog (Nat.cast_nonneg N)).trans_eq ?_
  ring

/-- The second branch transfer inequality in Section 3.1. An upper bound on the
weighted high-energy entropy contributes additively to the low-energy estimate. -/
theorem normalizedEntropy_branch_transfer {χ F G : Configuration N → ℝ} {p q E : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hχ : ∀ᵐ V ∂volume, χ V ∈ Set.Icc (0 : ℝ) 1)
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V) (hG : ∀ᵐ V ∂volume, 0 < G V)
    (hmass : ∫ V, χ V * F V = p) (mG : ∫ V, G V = 1)
    (iF : Integrable (entropyDensity F G))
    (i₁ : Integrable (entropyDensity (localizedDensity χ F p) G))
    (i₂ : Integrable (entropyDensity (localizedDensity (1 - χ) F q) G))
    (hhigh : q * normalizedEntropy (localizedDensity (1 - χ) F q) G ≤ E) :
    normalizedEntropy F G ≤ normalizedEntropy (localizedDensity χ F p) G + E := by
  have m₁ := integral_localizedDensity hp hmass
  have h₁ : ∀ᵐ V ∂volume, 0 ≤ localizedDensity χ F p V := by
    filter_upwards [hχ, hF] with V hx hy
    exact div_nonneg (mul_nonneg hx.1 hy) hp.le
  have hlow := normalizedEntropy_nonneg h₁ hG
    (Integrable.of_integral_ne_zero (m₁.trans_ne one_ne_zero))
    (Integrable.of_integral_ne_zero (mG.trans_ne one_ne_zero)) i₁ m₁ mG
  exact (normalizedEntropy_localized_le hp hq hpq hχ hF hG iF i₁ i₂).trans
    (add_le_add (mul_le_of_le_one_left hlow (by linarith)) hhigh)

end FengWangKac
