import FengWangKac.IMSDefect
import FengWangKac.IMSDissipation

/-!
# Combining the two local defect estimates

Each local bound is required only for a strictly positive branch mass.
The entropy loss of log 2 per system and the dissipation loss of order
N⁻² fit into the same finite-particle correction at radii at least one.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

private theorem ims_weight_bound {z x y : ℝ} (hz : 0 ≤ z) (h : 0 < z → x ≤ y) :
    z * x ≤ z * y := by
  rcases hz.eq_or_lt with he|he
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h he) he.le

private theorem ims_errors {N : ℕ} {C A R U V D E : ℝ} (hN : 0 < N)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hR : 1 ≤ R) (hU : 0 ≤ U)
    (he : V ≤ U + log 2 / N) (hd : E ≤ D + 4 * C / (N : ℝ) ^ 2) :
    (1 / 2 : ℝ) * E + A * R * (V + 1 / N) ≤
    (1 / 2 : ℝ) * D + (2 * C + 2 * A) * R * (U + 1 / N) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hr := zero_lt_one.trans_le hR
  have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h₁ : V + 1 / N ≤ 2 * (U + 1 / N) := by
    linarith only [he, hU, div_le_div_of_nonneg_right hlog hn'.le]
  have h₂ : 1 / (N : ℝ) ^ 2 ≤ R * (U + 1 / N) := by
    have h₃ : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    refine (one_div_le_one_div_of_le hn' h₃).trans ?_
    exact (le_add_of_nonneg_left hU).trans (le_mul_of_one_le_left (by positivity) hR)
  have ha := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hA hr.le)
  have hb := mul_le_mul_of_nonneg_left h₂ hC
  have hc : 4 * C / (N : ℝ) ^ 2 ≤ 4 * (C * (R * (U + 1 / N))) := by
    convert mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 4) using 1
    ring
  linarith only [hd, ha, hc]

variable {N : ℕ} {F ρ σ : Configuration N → ℝ} {K δ C R G H A : ℝ}
  {P : Configuration N → Configuration N} {f : Velocity → ℝ}

/-- Small-velocity estimate for any square partition satisfying the
support and collision bounds of Section 5.3. -/
theorem SmoothPartition.combine (s : SmoothPartition f δ C ρ σ)
    (hN : 0 < N) (hC : 0 ≤ C) (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hF : EntropyPair F (tensorDensity f)) (hs : Function.support F ⊆ lowEnergy K N)
    (hb : FluxBounds f G H) (hp : HasWeakRelativeScore F f P)
    (hi : Integrable (dissipationDensity F P)) (hJ : ContDiff ℝ 1 (smallMeanFlux f R))
    (h₀ : 0 < imsMass ρ F →
      integratedFluxDefect (imsDensity ρ F) (imsScore ρ P) (smallFlux f R) (smallMeanFlux f R) ≤
      (1 / 2 : ℝ) * dissipation (imsDensity ρ F) (imsScore ρ P) +
        A * R * (normalizedEntropy (imsDensity ρ F) (tensorDensity f) + 1 / N))
    (h₁ : 0 < imsMass σ F →
      integratedFluxDefect (imsDensity σ F) (imsScore σ P) (smallFlux f R) (smallMeanFlux f R) ≤
      (1 / 2 : ℝ) * dissipation (imsDensity σ F) (imsScore σ P) +
        A * R * (normalizedEntropy (imsDensity σ F) (tensorDensity f) + 1 / N)) :
    integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
      (1 / 2 : ℝ) * dissipation F P +
        (2 * C + 2 * A) * R * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  have hm := imsMass_add hF s.smooth₀.continuous s.smooth₁.continuous s.square_sum
  have he := imsEntropy_le hF s.smooth₀.continuous s.smooth₁.continuous s.square_sum
  have hd := (s.dissipation_le hF hs hb.diff.continuous hp hi).2.2
  have hsum := ims_errors hN hC hA hR hF.entropy_nonneg he hd
  rw [s.defect_balance hF hs hb hp hJ]
  refine (add_le_add (ims_weight_bound (imsMass_nonneg hF.nonneg ρ) h₀)
    (ims_weight_bound (imsMass_nonneg hF.nonneg σ) h₁)).trans ?_
  apply le_trans _ hsum
  conv_rhs =>
    enter [2, 2, 2]
    rw [← hm]
  exact le_of_eq (by ring)

end FengWangKac
