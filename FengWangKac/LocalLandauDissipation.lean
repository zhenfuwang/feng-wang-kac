import FengWangKac.WeightedContinuum
import FengWangKac.TruncatedGroundState
import FengWangKac.LocalLandauCentering
import FengWangKac.MomentEntropyDecayInterpolation

/-!
# A time-independent entropy estimate from finite-time regularity

Only the ceiling K is shared across time intervals. The constants
in the local envelopes disappear after justifying integration by parts.
-/

noncomputable section
open MeasureTheory Real Metric

namespace FengWangKac.LocalLandauInputs

theorem entropy_cutoff {K : ℝ} (hK : 0 < K) :
    ∃ A > (0 : ℝ), ∀ {a : InitialBounds} {u : ℝ → Velocity → ℝ},
      LocalLandauInputs a u → ∀ t : ℝ, 0 < t → (∀ v, u t v ≤ K) →
      Integrable (fun v => bracket v ^ 100 * u t v) →
      ∀ R : ℝ, 1 ≤ R → velocityEntropy (u t) maxwellian ≤
        A * R^5 * (∫ v, bracket v ^ 5 * u t v)^2 * landauEntropyDissipation (u t) +
        A / R^98 * (1 + ∫ v, bracket v ^ 100 * u t v) := by
  obtain ⟨C,hC,hc⟩ := entropy_le_truncated_fisher K hK
  obtain ⟨B,hB,hb⟩ := weighted_fisher_of_dissipation K
  refine ⟨C*B+C,by positivity,?_⟩
  intro a u h t ht hu hi R hR
  have hr := zero_lt_one.trans_le hR
  have hf := h.positiveDensity t ht.le
  obtain ⟨hj,hm,_⟩ := moment5_of_moment100 hf hi
  obtain ⟨D,hd⟩ := h.continuum_data ht
  obtain ⟨_,_,_,_,G,_,hn⟩ := h.nearby t ht
  have hg := (hn t (mem_ball_self ht)).2.1.gradient
  have hs : ContDiff ℝ 1 (u t) := (h.space t ht).of_le (by norm_num)
  have hw := hf.integrable_weighted_fisher hs hg
  have he := hb (u t) D hf hu (h.energy t ht.le) (hs.differentiable le_rfl) hd
    (h.continuum_centered ht) hj hm (h.dissipation_integrable ht) hw
  refine (hc 100 (by decide) (u t) hf hs hu hi hw R hR).trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C*R^5)).trans ?_
    have hd' := landauEntropyDissipation_nonneg (fun v => (hf.pos v).le)
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hC.le
      (pow_nonneg hr.le 5)) (sq_nonneg (∫ v, bracket v ^ 5 * u t v))) hd']
  · have hn' : 0 ≤ ∫ v, bracket v ^ 100 * u t v :=
      integral_nonneg fun v => mul_nonneg (pow_nonneg (bracket_pos v).le _) (hf.pos v).le
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg hC.le hB.le)) (by positivity)) (by positivity)

end FengWangKac.LocalLandauInputs
