import FengWangKac.GroundStateBasic

/-!
# Entropy controlled by a weighted squared distance

Subtracting the linear term from the relative entropy integrand leaves
a quadratic zero at equilibrium. For large ratios only an upper bound
on the logarithm is needed. The Gaussian bounds provide one with a
quadratic velocity weight.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.GroundState

variable {f : Velocity → ℝ} {l L : ℝ}

theorem weighted_integrable (hl : 0 < l) (hL : 0 < L) (hg : GaussianProfile l L f)
    (hf : ContDiff ℝ 1 f) :
    Integrable (fun v => bracket v ^ 2 * deviation (groundState f) v) := by
  have hm : Integrable (fun v => bracket v ^ 2 * maxwellian v) := by
    refine (integrable_entropyEnvelope (by norm_num : (0 : ℝ) < 1 / 2) 1 maxwellianScale⁻¹).congr ?_
    filter_upwards with v
    rw [entropyEnvelope,one_mul,maxwellian]
  have hc : Continuous (fun v => bracket v ^ 2) := by simp only [bracket_sq]; fun_prop
  have hd := (smooth hf hg.pos).continuous
  have he : Continuous (deviation (groundState f)) :=
    ((hd.sub continuous_const).pow 2).mul maxwellian_smooth.continuous
  refine ((hg.exponentialEnergy hl hL).second_moment.1.add'' hm).mono'
    (hc.mul he).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (deviation_nonneg _ _)), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [deviation, ← square hg.pos v]
  nlinarith only [mul_pos (pos hg.pos v) (maxwellian_pos v)]

private theorem scalar {z B R : ℝ} (hz : 0 < z) (hB : 0 ≤ B) (hR : 1 ≤ R)
    (hb : 1 + log (z ^ 2) ≤ B * R) :
    z ^ 2 * log (z ^ 2) - z ^ 2 + 1 ≤ (5 + 4 * B) * R * (z - 1) ^ 2 := by
  have hr := zero_lt_one.trans_le hR
  rcases le_total z 2 with hz' | hz'
  · have he : log (z ^ 2) ≤ 2 * (z - 1) := by
      rw [log_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hz) zero_le_two
    calc
      _ ≤ z ^ 2 * (2 * (z - 1)) - z ^ 2 + 1 := by gcongr
      _ = (2 * z + 1) * (z - 1) ^ 2 := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (show 2 * z + 1 ≤ 5 + 4 * B by linarith).trans
          (le_mul_of_one_le_right (by positivity) hR)
  · calc
      _ ≤ z ^ 2 * (B * R) := by
        have hi := mul_le_mul_of_nonneg_left hb (sq_nonneg z)
        nlinarith only [hi,hz']
      _ ≤ 4 * (z - 1) ^ 2 * (B * R) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith only [hz']
      _ = (4 * B) * R * (z - 1) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

def entropyFactor (l L : ℝ) := 5 + 4 * landauEntropyVariableBound l L

theorem entropyFactor_pos (l : ℝ) (hL : 0 < L) : 0 < entropyFactor l L := by
  have := logProfileBound_pos l hL
  unfold entropyFactor landauEntropyVariableBound
  positivity

theorem entropy_pointwise (hl : 0 < l) (hL : 0 < L) (hg : GaussianProfile l L f)
    (hd : Differentiable ℝ f) (v : Velocity) :
    f v * log (f v / maxwellian v) - f v + maxwellian v ≤
      entropyFactor l L * (bracket v ^ 2 * deviation (groundState f) v) := by
  have hb := hg.entropyVariable_bound hl hL hd v
  rw [Real.norm_eq_abs, landauEntropyVariable, abs_le] at hb
  have hB : 0 ≤ landauEntropyVariableBound l L := by
    have := logProfileBound_pos l hL
    unfold landauEntropyVariableBound
    positivity
  have hs : groundState f v ^ 2 = f v / maxwellian v :=
    Real.sq_sqrt (div_pos (hg.pos v) (maxwellian_pos v)).le
  have hi := scalar (pos hg.pos v) hB (one_le_pow₀ (bracket_ge_one v) (n := 2)) (by rw [hs]; exact hb.2)
  have hh := mul_le_mul_of_nonneg_right hi (maxwellian_pos v).le
  rw [add_mul, sub_mul, one_mul, mul_right_comm (groundState f v ^ 2), square hg.pos, hs] at hh
  exact hh.trans_eq (by unfold entropyFactor deviation; ring)

theorem entropy_le_weighted (hl : 0 < l) (hL : 0 < L) (hg : GaussianProfile l L f)
    (hf : ContDiff ℝ 1 f) :
    velocityEntropy f maxwellian ≤ entropyFactor l L *
      ∫ v, bracket v ^ 2 * deviation (groundState f) v := by
  obtain ⟨B,hB,hb⟩ := equilibrium_entropy_majorant hl hL
  have hc := hf.continuous.div maxwellian_smooth.continuous (fun v => (maxwellian_pos v).ne')
  have he : Integrable (fun v => f v * log (f v / maxwellian v)) := by
    refine hB.mono' (hf.continuous.mul (hc.log
      (fun v => (div_pos (hg.pos v) (maxwellian_pos v)).ne'))).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using hb f hg
  have hi := integral_mono ((he.sub' hg.integrable).add'' maxwellian_integrable)
    ((weighted_integrable hl hL hg hf).const_mul (entropyFactor l L))
    (entropy_pointwise hl hL hg (hf.differentiable le_rfl))
  rw [integral_add (he.sub' hg.integrable) maxwellian_integrable, integral_sub he hg.integrable,
    integral_const_mul, hg.mass, integral_maxwellian, sub_add_cancel] at hi
  exact hi

end FengWangKac.GroundState
