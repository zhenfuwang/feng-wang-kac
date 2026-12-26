import FengWangKac.IMS

/-!
# The small-velocity defect for every positive truncation radius

The small test vanishes when twice the radius is at most one. On the
remaining radii the exceptional-branch entropy constant and the partition
error can both be absorbed using 1 ≤ 2 R.
-/

noncomputable section

open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

private theorem weighted_branch {z x y : ℝ} (hz : 0 ≤ z) (h : 0 < z → x ≤ y) :
    z * x ≤ z * y := by
  rcases hz.eq_or_lt with rfl|hpos
  · simp
  exact mul_le_mul_of_nonneg_left (h hpos) hz

private theorem combine_branches {N : ℕ} {C A R H H₀ H₁ D D₀ D₁ m n : ℝ} (hN : 0 < N)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hR : 1 ≤ 2 * R) (hH : 0 ≤ H) (hm : m + n = 1)
    (he : m * H₀ + n * H₁ ≤ H + log 2 / N)
    (hd : m * D₀ + n * D₁ ≤ D + 4 * C / (N : ℝ) ^ 2) :
    m * (1 / 2 * D₀ + A * R * (H₀ + 1 / N)) +
    n * (1 / 2 * D₁ + A * R * (H₁ + 1 / N)) ≤
    1 / 2 * D + (4 * C + 2 * A) * R * (H + 1 / N) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hr : 0 ≤ R := by linarith
  have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have he' : m * H₀ + n * H₁ + 1 / N ≤ 2 * (H + 1 / N) := by
    linarith only [he, hH, div_le_div_of_nonneg_right hlog hn'.le]
  have hd' : 1 / (N : ℝ) ^ 2 ≤ (2 * R) * (H + 1 / N) := by
    refine (one_div_le_one_div_of_le hn' (show (N : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith)).trans ?_
    exact (le_add_of_nonneg_left hH).trans (le_mul_of_one_le_left (by positivity) hR)
  have hc' : 4 * C / (N : ℝ) ^ 2 ≤ 4 * C * ((2 * R) * (H + 1 / N)) := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left hd' (by positivity)
  have ha := mul_le_mul_of_nonneg_left he' (mul_nonneg hA hr)
  have hm' := congrArg (fun z => z * (A * R * (1 / (N : ℝ)))) hm
  dsimp only at hm'
  linarith only [hd, hc', ha, hm']

/-- The small-velocity estimate of Section 5.3 for all radii, with the same
spatial hypotheses and half-dissipation coefficient as at large radii. -/
theorem small_velocity_estimate_all_radii (G H K l L : ℝ) (hK : 0 < K) (hl : 0 < l)
    (hL : 0 < L) :
    ∃ A : ℝ, 0 < A ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f →
      ContDiff ℝ (1 + 1) f → FluxBounds f G H → EntropyPair F (tensorDensity f) →
      Function.support F ⊆ lowEnergy K N → HasWeakRelativeScore F f P →
      Integrable (dissipationDensity F (absoluteScore f P)) → ∀ R : ℝ, 0 < R →
      integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
        (1 / 2 : ℝ) * dissipation F P + A * R * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  obtain ⟨c,hc,δ,hδ,hmacro⟩ := uniform_macro_coercivity hl hL
  obtain ⟨C,hC,hpart⟩ := exists_smoothPartition hδ
  obtain ⟨B,hB,h₀⟩ := good_defect_estimate_all_radii G H K l L c hK hl hL hc
    (1 / 2) (by norm_num)
  obtain ⟨D,hD,h₁⟩ := exceptional_defect_estimate G H K l L δ (1 / 2) hK.le hl hL hδ (by norm_num)
  let A := max B (2 * D)
  have hA : 0 < A := hB.trans_le (le_max_left _ _)
  refine ⟨4 * C + 2 * A, by positivity, fun {N} hN f F P hf hcont hb hF hs hp ha R hR => ?_⟩
  by_cases hr : 2 * R ≤ 1
  · have hz (V : Configuration N) (i : Fin N) : smallFluxTest f R V i = 0 :=
      smallFluxTest_zero hR (hr.trans (bracket_ge_one _))
    change -(∑ i, ∫ V, ⟪P V i, smallFluxTest f R V i⟫_ℝ * F V) / N ≤ _
    simp only [hz, inner_zero_right, zero_mul, integral_zero, sum_const_zero, neg_zero, zero_div]
    have hd := dissipation_nonneg hF.nonneg P
    have he := hF.entropy_nonneg
    positivity
  have hr' := le_of_not_ge hr
  obtain ⟨ρ,σ,s⟩ := hpart hN f
  have hg := contDiff_logGradient hf.pos hcont
  have hJ := hf.meanFlux_regular hl hL hcont hb
  have hJR := hb.smallMeanFlux_contDiff (hf.fluxWeight hl hL) hcont.continuous hg R
  have hd (i j : Fin N) (hne : i ≠ j) :
      Integrable (fun V => directedDefect f (V i) (V j) * F V) :=
    hp.integrable_directed hF.integrable_left hF.nonneg hs hb hne
  obtain ⟨hrem,hz⟩ := hp.remainder_zero hs hg hb hd
  obtain ⟨hv,ht⟩ := spatial_integrability hp hf.pos hF.integrable_left hs hb hJ hd
  have hi := (dissipation_balance hf.pos ha ht hv hrem hz).1
  obtain ⟨hi₀,hi₁,hdis⟩ := s.dissipation_le hF hs hg.continuous hp hi
  have hm := imsMass_add hF s.smooth₀.continuous s.smooth₁.continuous s.square_sum
  have he := imsEntropy_le hF s.smooth₀.continuous s.smooth₁.continuous s.square_sum
  rw [s.defect_balance hF hs hb hp hJR]
  refine le_trans (add_le_add (weighted_branch (imsMass_nonneg hF.nonneg ρ) ?_)
    (weighted_branch (imsMass_nonneg hF.nonneg σ) ?_))
    (combine_branches hN hC.le hA.le hr' hF.entropy_nonneg hm he hdis)
  · intro hρ
    have hpair := imsDensity_entropyPair hF s.smooth₀.continuous s.square_sum hρ
    have hscore := hp.ims hF.integrable_left hs hg.continuous s.smooth₀
    have hsup : ∀ᵐ V ∂volume, imsDensity ρ F V ≠ 0 → V ∈ goodConfigurations f δ N :=
      ae_of_all _ fun V hw => s.support₀ ((imsDensity_support ρ F hw).2)
    have hest := h₀ hN f _ _ hf hcont hb hpair (imsDensity_lowEnergy ρ hs) (hmacro f hf)
      hsup hscore hi₀ R hR
    have hne := hpair.entropy_nonneg
    exact hest.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left B (2 * D)) hR.le) (by positivity)))
  · intro hσ
    have hpair := imsDensity_entropyPair hF s.smooth₁.continuous
      (fun V => (add_comm _ _).trans (s.square_sum V)) hσ
    have hscore := hp.ims hF.integrable_left hs hg.continuous s.smooth₁
    have hsup : Function.support (imsDensity σ F) ⊆ badConfigurations f δ N :=
      fun _ hw => s.support₁ ((imsDensity_support σ F hw).2)
    have hest := h₁ hN f _ _ hf hcont.continuous hg hb hpair (imsDensity_lowEnergy σ hs)
      hsup hscore hi₁ R hR
    have hne := hpair.entropy_nonneg
    have hDA : D ≤ A * R := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right B (2 * D)) hR.le)
      linarith only [le_mul_of_one_le_right hD.le hr']
    exact hest.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hDA (by positivity)))

end FengWangKac
