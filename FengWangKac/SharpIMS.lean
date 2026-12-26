import FengWangKac.IMS

import FengWangKac.SharpGoodFlux

/-!
# Removing the good-configuration restriction

The IMS localization error scales as the inverse square of the particle
number. The mixing entropy costs at most log 2 before normalization.
-/

noncomputable section

open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac.Sharp

private theorem weighted_branch {z x y : ℝ} (hz : 0 ≤ z) (h : 0 < z → x ≤ y) :
    z * x ≤ z * y := by
  rcases hz.eq_or_lt with rfl|hpos
  · simp
  exact mul_le_mul_of_nonneg_left (h hpos) hz

private theorem combine_branches {N : ℕ} {C A ε H H₀ H₁ D D₀ D₁ m n : ℝ} (hN : 0 < N)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hε : 0 < ε) (hH : 0 ≤ H) (hm : m + n = 1)
    (he : m * H₀ + n * H₁ ≤ H + log 2 / N)
    (hd : m * D₀ + n * D₁ ≤ D + 4 * C / (N : ℝ) ^ 2) :
    m * (ε * D₀ + A * (H₀ + 1 / N)) +
    n * (ε * D₁ + A * (H₁ + 1 / N)) ≤
    ε * D + (4 * ε * C + 2 * A) * (H + 1 / N) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have he' : m * H₀ + n * H₁ + 1 / N ≤ 2 * (H + 1 / N) := by
    linarith only [he, hH, div_le_div_of_nonneg_right hlog hn'.le]
  have hd' : 1 / (N : ℝ) ^ 2 ≤ (H + 1 / N) := by
    refine (one_div_le_one_div_of_le hn' (show (N : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith)).trans ?_
    exact le_add_of_nonneg_left hH
  have hc' : 4 * C / (N : ℝ) ^ 2 ≤ 4 * C * ((H + 1 / N)) := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left hd' (by positivity)
  have ha := mul_le_mul_of_nonneg_left he' hA
  have hm' := congrArg (fun z => z * (A * (1 / (N : ℝ)))) hm
  dsimp only at hm'
  linarith only [mul_le_mul_of_nonneg_left hd hε.le, mul_le_mul_of_nonneg_left hc' hε.le, ha, hm']

theorem small_flux_defect (G H K l L ε : ℝ) (hK : 0 < K) (hl : 0 < l)
    (hL : 0 < L) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f →
      ContDiff ℝ (1 + 1) f → FluxBounds f G H → EntropyPair F (tensorDensity f) →
      Function.support F ⊆ lowEnergy K N → HasWeakRelativeScore F f P →
      Integrable (dissipationDensity F P) → ∀ R : ℝ, 0 < R →
      integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
        ε * dissipation F P + A * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  obtain ⟨c,hc,δ,hδ,hmacro⟩ := uniform_macro_coercivity hl hL
  obtain ⟨C,hC,hpart⟩ := exists_smoothPartition hδ
  obtain ⟨B,hB,h₀⟩ := good_flux_defect G H K l L c hK hl hL hc ε hε
  obtain ⟨D,hD,h₁⟩ := exceptional_defect_estimate G H K l L δ ε hK.le hl hL hδ hε
  let A := max B D
  have hA : 0 < A := hB.trans_le (le_max_left _ _)
  refine ⟨4 * ε * C + 2 * A, by positivity, fun {N} hN f F P hf hcont hb hF hs hp hi R hR => ?_⟩
  obtain ⟨ρ,σ,s⟩ := hpart hN f
  have hg := contDiff_logGradient hf.pos hcont
  have hJR := hb.smallMeanFlux_contDiff (hf.fluxWeight hl hL) hcont.continuous hg R
  obtain ⟨hi₀,hi₁,hdis⟩ := s.dissipation_le hF hs hg.continuous hp hi
  have hm := imsMass_add hF s.smooth₀.continuous s.smooth₁.continuous s.square_sum
  have he := imsEntropy_le hF s.smooth₀.continuous s.smooth₁.continuous s.square_sum
  rw [s.defect_balance hF hs hb hp hJR]
  refine le_trans (add_le_add (weighted_branch (imsMass_nonneg hF.nonneg ρ) ?_)
    (weighted_branch (imsMass_nonneg hF.nonneg σ) ?_))
    (combine_branches hN hC.le hA.le hε hF.entropy_nonneg hm he hdis)
  · intro hρ
    have hpair := imsDensity_entropyPair hF s.smooth₀.continuous s.square_sum hρ
    have hscore := hp.ims hF.integrable_left hs hg.continuous s.smooth₀
    have hsup : ∀ᵐ V ∂volume, imsDensity ρ F V ≠ 0 → V ∈ goodConfigurations f δ N :=
      ae_of_all _ fun V hw => s.support₀ ((imsDensity_support ρ F hw).2)
    have hest := h₀ hN f _ _ hf hcont hb hpair (imsDensity_lowEnergy ρ hs) (hmacro f hf)
      hsup hscore hi₀ R hR
    have hne := hpair.entropy_nonneg
    exact hest.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_max_left B D) (by positivity)))
  · intro hσ
    have hpair := imsDensity_entropyPair hF s.smooth₁.continuous
      (fun V => (add_comm _ _).trans (s.square_sum V)) hσ
    have hscore := hp.ims hF.integrable_left hs hg.continuous s.smooth₁
    have hsup : Function.support (imsDensity σ F) ⊆ badConfigurations f δ N :=
      fun _ hw => s.support₁ ((imsDensity_support σ F hw).2)
    have hest := h₁ hN f _ _ hf hcont.continuous hg hb hpair (imsDensity_lowEnergy σ hs)
      hsup hscore hi₁ R hR
    have hne := hpair.entropy_nonneg
    have hDA : D ≤ A := le_max_right _ _
    exact hest.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hDA (by positivity)))

end FengWangKac.Sharp
