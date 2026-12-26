import FengWangKac.ExceptionalScore
import FengWangKac.DeviationMacroscopic

/-!
# Defect estimate for exceptional configurations

Lemma 5.6. The first estimate only uses the energy support of the
particle law. On the exceptional branch the entropy cost of a large
deviation absorbs its constant error. Neither bound requires permutation
symmetry of the particle law.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {P : Configuration N → Configuration N}
  {f : Velocity → ℝ} {G H K R ε C δ : ℝ}

private theorem smallDefectDensity_le (h : FluxBounds f G H) (hN : 0 < N)
    (hK : 0 ≤ K) (hε : 0 < ε) (hC : 0 ≤ C) (hs : Function.support F ⊆ lowEnergy K N)
    (hψ : ∀ v, |smallMeanDefect f R v| ≤ C * bracket v)
    (P : Configuration N → Configuration N) {V : Configuration N} (hv : 0 ≤ F V) :
    smallDefectDensity F P f R V ≤ ε * dissipationDensity F P V +
      (tailPairConstant G H ε * K ^ 2 / 2 + C * √K) * F V := by
  by_cases hz : F V = 0
  · simp [smallDefectDensity, dissipationDensity, hz]
  have h₁ := h.smallPairTerm_le hN hε R (hs hz) (P V)
  have h₂ := small_mean_lowEnergy hN hK hC hψ (hs hz)
  rw [smallDefectDensity, sub_eq_add_neg, ← neg_div]
  refine (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) hv).trans_eq ?_
  unfold dissipationDensity
  ring

/-- The coarse error depends on the Gaussian and logarithmic derivative
bounds, the energy level and the fraction of dissipation absorbed. -/
theorem small_velocity_coarse (G H K l L ε : ℝ) (hK : 0 ≤ K) (hl : 0 < l)
    (hL : 0 < L) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f → Continuous f →
      ContDiff ℝ 1 (logGradient f) → FluxBounds f G H →
      EntropyPair F (tensorDensity f) → Function.support F ⊆ lowEnergy K N →
      HasWeakRelativeScore F f P → Integrable (dissipationDensity F P) →
      ∀ R : ℝ, 0 < R →
      integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
        ε * dissipation F P + B := by
  obtain ⟨C,hC,hpoint⟩ := small_velocity_pointwise G H L l hL.le hl
  let D := tailPairConstant G H ε * K ^ 2 / 2 + C * √K
  refine ⟨max 1 D, zero_lt_one.trans_le (le_max_left _ _),
    fun {N} hN f F P hf hcont hg h hF hs hp hi R hR => ?_⟩
  have hJ := h.smallMeanFlux_contDiff (hf.fluxWeight hl hL) hcont hg R
  obtain ⟨hd,heq⟩ := hp.smallDefect_eq hF.integrable_left hs h hJ
  have hgauss : ∀ᵐ v ∂volume, ‖f v‖ ≤ L * exp (-l * ‖v‖ ^ 2) := by
    filter_upwards [hf.upper] with v hv
    rwa [Real.norm_of_nonneg (hf.pos v).le]
  have hψ (v : Velocity) : |smallMeanDefect f R v| ≤ C * bracket v :=
    (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (hpoint f h hcont.aestronglyMeasurable hgauss R hR v).2
  rw [heq]
  have hu := hi.const_mul ε
  have hv := hF.integrable_left.const_mul D
  refine (integral_mono_ae hd (hu.add hv)
    (hF.nonneg.mono fun _ hw => smallDefectDensity_le h hN hK hε hC.le hs hψ P hw)).trans ?_
  rw [integral_add' hu hv, integral_const_mul, integral_const_mul, hF.mass, mul_one]
  exact add_le_add le_rfl (le_max_right _ _)

private theorem vanishes_off_bad (hs : Function.support F ⊆ badConfigurations f δ N) :
    F =ᵐ[volume.restrict (badConfigurations f δ N)ᶜ] 0 := by
  filter_upwards [ae_restrict_mem measurableSet_badConfigurations.compl] with V hv
  exact not_not.mp fun hn => hv (hs hn)

/-- Lemma 5.6, with constants uniform in the particle count, the reference
density and the truncation radius. -/
theorem exceptional_defect_estimate (G H K l L δ ε : ℝ) (hK : 0 ≤ K) (hl : 0 < l)
    (hL : 0 < L) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f → Continuous f →
      ContDiff ℝ 1 (logGradient f) → FluxBounds f G H →
      EntropyPair F (tensorDensity f) → Function.support F ⊆ lowEnergy K N →
      Function.support F ⊆ badConfigurations f δ N →
      HasWeakRelativeScore F f P → Integrable (dissipationDensity F P) →
      ∀ R : ℝ, 0 < R →
      integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
        ε * dissipation F P + C * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  obtain ⟨B,hB,hcoarse⟩ := small_velocity_coarse G H K l L ε hK hl hL hε
  refine ⟨B * EntropyPair.rareEventConstant 26 (deviationRate δ),
    mul_pos hB (EntropyPair.rareEventConstant_pos (deviationRate_pos hδ)),
    fun {N} hN f F P hf hcont hg h hF hs hbad hp hi R hR => ?_⟩
  have hb := hF.badConfigurations_support_le hN hδ (ae_of_all _ fun v => (hf.pos v).le)
    hf.mass (vanishes_off_bad hbad)
  refine (hcoarse hN f F P hf hcont hg h hF hs hp hi R hR).trans (add_le_add le_rfl ?_)
  rw [mul_assoc]
  exact le_mul_of_one_le_right hB.le hb

end FengWangKac
