import FengWangKac.FluxReduction

/-!
# Assembly of the defect estimate at all radii

Proposition 3.5 needs an estimate at every positive radius. At radii
below one, evaluate the exact defect decomposition at one half. The
small-velocity field vanishes there and the support condition bounds
the empirical tail energy deterministically. At larger radii the sole
remaining input is the small-velocity inequality of Section 5.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {f : Velocity → ℝ} {F : Configuration N → ℝ}
  {P : Configuration N → Configuration N} {K : ℝ}

theorem small_defect_half (F : Configuration N → ℝ) (P : Configuration N → Configuration N)
    (f : Velocity → ℝ) :
    integratedFluxDefect F P (smallFlux f (1 / 2)) (smallMeanFlux f (1 / 2)) = 0 := by
  have he (v : Velocity) : fluxCutoff (1 / 2) v = 0 :=
    fluxCutoff_zero (by norm_num) (by linarith [bracket_ge_one v])
  simp only [integratedFluxDefect, fluxDifference, smallMeanFlux, smallFlux, he]
  simp

theorem EntropyPair.velocity_tail_support (h : EntropyPair F (tensorDensity f))
    (hN : 0 < N) (hs : Function.support F ⊆ lowEnergy K N) (R : ℝ) :
    (∫ V, velocityTailSum R V * F V) / N ≤ K := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  apply (div_le_iff₀ hn).mpr
  refine (integral_mono_ae (velocityTailSum_integrable h hs R)
    (h.integrable_left.const_mul (K * N)) ?_).trans_eq ?_
  · filter_upwards [h.nonneg] with V hv
    by_cases hz : F V = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_right ((velocityTailSum_le R V).trans (hs hz)) hv
  · rw [integral_const_mul, h.mass, mul_one]

/-- Uniform coarse estimate independent of the particle count, with no
hypothesis on the small-velocity score pairing. -/
theorem defect_coarse (G H K l L : ℝ) (hK : 0 ≤ K) (hl : 0 < l) (hL : 0 < L) :
    ∃ M : ℝ, 0 < M ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f → Continuous f →
      ContDiff ℝ 1 (logGradient f) → FluxBounds f G H →
      EntropyPair F (tensorDensity f) → Function.support F ⊆ lowEnergy K N →
      HasWeakRelativeScore F f P → Integrable (dissipationDensity F (absoluteScore f P)) →
      integratedDefect f F ≤ dissipation F P + M := by
  obtain ⟨C,c,hC,hc,hψ⟩ := large_velocity_pointwise G H L l hL.le hl
  let B := (tailPairConstant G H 1 * K + C) / (1 / 2)
  refine ⟨max 1 (B * K + C), zero_lt_one.trans_le (le_max_left _ _),
    fun {N} hN f F P hf hcont hg hb hF hs hp ha => ?_⟩
  have h₀ := hF.integrable_left
  have hw := hf.fluxWeight hl hL
  have hJ := hb.meanFlux_contDiff hw hcont hg
  have hJR := hb.largeMeanFlux_contDiff hw hcont hg (1 / 2)
  have hd (i j : Fin N) (hne : i ≠ j) :
      Integrable (fun V => directedDefect f (V i) (V j) * F V) :=
    hp.integrable_directed h₀ hF.nonneg hs hb hne
  obtain ⟨hr,hz⟩ := hp.remainder_zero hs hg hb hd
  obtain ⟨hv,ht⟩ := spatial_integrability hp hf.pos h₀ hs hb hJ hd
  have hi := (dissipation_balance hf.pos ha ht hv hr hz).1
  have hgauss : ∀ᵐ v ∂volume, ‖f v‖ ≤ L * exp (-l * ‖v‖ ^ 2) := by
    filter_upwards [hf.upper] with v hv
    rw [Real.norm_of_nonneg (hf.pos v).le]
    exact hv
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hpoint := hψ f hb hcont.aestronglyMeasurable hgauss (1 / 2) hhalf
  rw [hp.integratedDefect_split h₀ hs hb hw hg hJ hJR hd, small_defect_half, zero_add]
  refine (large_integral_le hb hN one_pos hhalf hC.le hs hpoint hp hF hJR hi).trans ?_
  rw [one_mul, add_assoc]
  have hB : 0 ≤ B := div_nonneg
    (add_nonneg (mul_nonneg (hb.tailPairConstant_nonneg one_pos) hK) hC.le) hhalf.le
  refine add_le_add le_rfl (le_trans ?_ (le_max_right _ _))
  exact add_le_add (mul_le_mul_of_nonneg_left (hF.velocity_tail_support hN hs _) hB)
    (mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))))

private theorem entropy_scale {U R : ℝ} (hU : 0 ≤ U) (hR : 1 ≤ R) (N : ℕ) :
    U / R ≤ R * (U + 1 / N) := by
  have h : U ≤ U + 1 / N := le_add_of_nonneg_right (by positivity)
  exact ((div_le_self hU hR).trans h).trans (le_mul_of_one_le_left (hU.trans h) hR)

private theorem coarse_absorption {M C c R : ℝ} (hM : 0 < M) (hc : 0 < c)
    (hC : M * exp c ≤ C) (hr : 0 < R) (hR : R < 1) :
    M ≤ C * exp (-c * R ^ 2) := by
  have h : -c ≤ -c * R ^ 2 := by
    have hr' : R ^ 2 ≤ 1 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hr' hc.le]
  calc
    M = M * exp c * exp (-c) := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    _ ≤ C * exp (-c * R ^ 2) := mul_le_mul hC (exp_le_exp.mpr h) (exp_pos _).le
      ((mul_pos hM (exp_pos c)).le.trans hC)

/-- Proposition 3.5 conditional on the small-velocity estimate of Section 5
only for radii at least one. Both output constants are chosen independently
of the radius, the density, and the particle count. -/
theorem defect_estimate (G H K l L A : ℝ) (hK : 0 ≤ K) (hl : 0 < l) (hL : 0 < L)
    (hA : 0 ≤ A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f → Continuous f →
      ContDiff ℝ 1 (logGradient f) → FluxBounds f G H →
      EntropyPair F (tensorDensity f) → Function.support F ⊆ lowEnergy K N →
      HasWeakRelativeScore F f P → Integrable (dissipationDensity F (absoluteScore f P)) →
      ∀ R : ℝ, 0 < R →
      (1 ≤ R → integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
        (1 / 2 : ℝ) * dissipation F P +
        A * R * (normalizedEntropy F (tensorDensity f) + 1 / N)) →
      integratedDefect f F ≤ dissipation F P +
        C * R * (normalizedEntropy F (tensorDensity f) + 1 / N) + C * exp (-c * R ^ 2) := by
  obtain ⟨c,hc,h⟩ := large_velocity_reduction G H K l L hK hl hL
  obtain ⟨B,hB,hb⟩ := h (1 / 2) (by norm_num)
  obtain ⟨M,hM,hm⟩ := defect_coarse G H K l L hK hl hL
  let C := max (A + B) (M * exp c)
  have h₁ : A + B ≤ C := le_max_left _ _
  have h₂ : M * exp c ≤ C := le_max_right _ _
  have hC := (add_pos_of_nonneg_of_pos hA hB).trans_le h₁
  refine ⟨C,c,hC,hc,fun {N} hN f F P hf hcont hg hflux hF hs hp ha R hr hsmall => ?_⟩
  have he := hF.entropy_nonneg
  have hU : 0 ≤ normalizedEntropy F (tensorDensity f) + 1 / N := by positivity
  rcases le_or_gt 1 R with hR|hR
  · have hlarge := hb hN f F P hf hcont hg hflux hF hs hp ha R hR
    have h₃ := mul_le_mul_of_nonneg_left (entropy_scale he hR N) hB.le
    have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hr.le) hU
    have h₅ := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hA).trans h₁)
      (exp_pos (-c * R ^ 2)).le
    linarith only [hlarge, hsmall hR, h₃, h₄, h₅]
  · refine (hm hN f F P hf hcont hg hflux hF hs hp ha).trans ?_
    exact add_le_add (le_add_of_nonneg_right (by positivity)) (coarse_absorption hM hc h₂ hr hR)

end FengWangKac
