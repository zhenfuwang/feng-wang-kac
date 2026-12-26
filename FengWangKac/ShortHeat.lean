import FengWangKac.ShortHeatTime

/-!
# Uniform weighted dissipation along the short heat flow

The weighted entropy identity is integrated first on a positive time
interval. The endpoint entropy and the contribution from the weight
use only the uniform Gaussian upper bound. In particular, the final
constant is independent of the mass and the earliest positive time.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.ShortHeat

variable {s a b T α : ℝ} {g : Velocity → ℝ}

theorem Admissible.spatial (h : Admissible α g) (hα : 0 < α)
    (hs : 0 < s) (hst : s ≤ T) :
    (∫ x, weightedFisher g s x) ≤
      -(2 * ∫ x, entropyRate g s x) + 400 * ∫ x, moment α T x := by
  obtain ⟨hd,hz⟩ := h.transport_integral hα hs
  have hi := h.rate_integrable hα hs
  have hm := moment_integrable hα (hs.trans_le hst)
  refine (integral_mono (h.fisher_integrable hα hs)
    (((hd.const_mul 2).sub (hi.const_mul 2)).add (hm.const_mul 400))
    (h.fisher_le hα hs hst)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add ((hd.const_mul 2).sub (hi.const_mul 2)) (hm.const_mul 400)]
  simp only [Pi.sub_apply]
  rw [integral_sub (hd.const_mul 2) (hi.const_mul 2),integral_const_mul,integral_const_mul,
    integral_const_mul,hz,mul_zero,zero_sub]

theorem Admissible.entropy_integral_bound (h : Admissible α g) (hα : 0 < α)
    (hs : 0 < s) (hst : s ≤ T) :
    |∫ x, entropy g s x| ≤ 2 * ∫ x, moment α T x := by
  rw [← Real.norm_eq_abs,← integral_const_mul]
  exact norm_integral_le_of_norm_le ((moment_integrable hα (hs.trans_le hst)).const_mul 2)
    (ae_of_all _ (h.entropy_bound hα hs hst))

theorem Admissible.dissipation (h : Admissible α g) (hα : 0 < α)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T) :
    (∫ s in a..b, ∫ x, weightedFisher g s x) ≤
      (8 + T * 400) * ∫ x, moment α T x := by
  have hb := ha.trans_le hab
  let M := ∫ x, moment α T x
  let R := fun s => ∫ x, entropyRate g s x
  let U := fun s => ∫ x, entropy g s x
  have hi : IntervalIntegrable R volume a b :=
    (h.rate_time hα ha hab).intervalIntegrable_of_Icc hab
  have hc : ContinuousOn U (Icc a b) :=
    fun s hs => (h.entropy_derivative hα (ha.trans_le hs.1)).continuousAt.continuousWithinAt
  have he : (∫ s in a..b, R s) = U b - U a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
      (fun s hs => h.entropy_derivative hα (ha.trans hs.1)) hi
  have hj := (h.fisher_time hα ha hb).intervalIntegrable_of_Icc (μ := volume) hab
  have hk : IntervalIntegrable (fun _ => 400 * M) volume a b := intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on hab hj (((hi.const_mul 2).neg).add hk)
    (fun s hs => h.spatial hα (ha.trans_le hs.1) (hs.2.trans hbT))).trans ?_
  rw [intervalIntegral.integral_add ((hi.const_mul 2).neg) hk]
  simp only [Pi.neg_apply]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,he,
    intervalIntegral.integral_const,smul_eq_mul]
  have hu : |U a| ≤ 2 * M := h.entropy_integral_bound hα ha (hab.trans hbT)
  have hv : |U b| ≤ 2 * M := h.entropy_integral_bound hα hb hbT
  have hm : 0 ≤ M := integral_nonneg (moment_nonneg _ _)
  change _ ≤ (8 + T * 400) * M
  linarith only [(abs_le.mp hu).2,(abs_le.mp hv).1,
    mul_le_mul_of_nonneg_right hbT hm, mul_nonneg ha.le hm]

/-- Uniform weighted time-integrated Fisher bound for arbitrary
measurable data under a Gaussian upper envelope. -/
theorem estimate {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    ∃ C > (0:ℝ), ∀ g, Admissible α g → ∀ a b, 0 < a → a ≤ b → b ≤ T →
      (∀ s ∈ Icc a b, Integrable (weightedFisher g s)) ∧
      IntervalIntegrable (fun s => ∫ x, weightedFisher g s x) volume a b ∧
      (∫ s in a..b, ∫ x, weightedFisher g s x) ≤ C := by
  have hm : 0 ≤ ∫ x, moment α T x := integral_nonneg (moment_nonneg _ _)
  refine ⟨(8 + T*400) * (∫ x, moment α T x) + 1, by positivity, ?_⟩
  intro g h a b ha hab hbT
  exact ⟨fun s hs => h.fisher_integrable hα (ha.trans_le hs.1),
    (h.fisher_time hα ha (ha.trans_le hab)).intervalIntegrable_of_Icc hab,
    (h.dissipation hα ha hab hbT).trans (le_add_of_nonneg_right zero_le_one)⟩

end FengWangKac.ShortHeat
