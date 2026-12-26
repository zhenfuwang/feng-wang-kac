import FengWangKac.ShortHeat
import FengWangKac.ShortLogIntegrated
import FengWangKac.ShortLogTime
import FengWangKac.ShortHeatEndpointBasic

/-!
# Integrated cost of starting or ending at zero heat scale

Both end segments are parametrized by the heat scale itself. On the
final segment the physical time runs backwards and the logarithmic
pairing is negated. The positive score term can be dropped on either
segment.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace FengWangKac.ShortLog
open ShortHeat

variable {u : ℝ → Velocity → ℝ} {f g : Velocity → ℝ} {α s t b M c C T : ℝ}
  {a : InitialBounds}

def massCost (α T : ℝ) := ∫ x, moment α T x

theorem massCost_nonneg (α T : ℝ) : 0 ≤ massCost α T :=
  integral_nonneg (moment_nonneg _ _)

def fisherCost (g : Velocity → ℝ) (s : ℝ) := ∫ x, weightedFisher g s x

theorem rate_lower (h : Growth f M) (hc : 0 < c) (hC : 0 < C) (hl : lower f c C)
    (hg : Admissible α g) (hα : 0 < α) (hs : 0 < s) (ht : s ≤ T) (hb : |b| ≤ 1) :
    -C * (massCost α T + fisherCost g s) ≤ ∫ v, rate f g s b v := by
  have hz : 0 ≤ ∫ v, cost f v * flow g s v :=
    integral_nonneg fun v => mul_nonneg
      (div_nonneg (sq_nonneg _) (pow_pos (bracket_pos _) _).le) (hg.flow_pos hs _).le
  rw [neg_mul,← zero_sub]
  exact le_trans (sub_le_sub (mul_nonneg hc.le hz) (mul_le_mul_of_nonneg_left
    (add_le_add (fourth_bound hg hα hs ht).2 le_rfl) hC.le)) (h.integrated hl hg hα hs hb)

theorem scale_bound (hα : 0 < α) (hT : 0 < T) (hC : 0 < C) :
    ∃ K > (0 : ℝ), ∀ g, Admissible α g → ∀ s, 0 < s → s ≤ T →
      ∀ W R : ℝ → ℝ, (∀ r ∈ Ioc 0 s, HasDerivAt W (R r) r ∧
        -C * (massCost α T + fisherCost g r) ≤ R r) →
      ∀ x, Tendsto W (𝓝[>] 0) (𝓝 x) → x ≤ W s + K := by
  obtain ⟨B,hB,he⟩ := ShortHeat.estimate hα hT
  have hm := massCost_nonneg α T
  refine ⟨C * (T * massCost α T + B),by positivity,?_⟩
  intro g hg s hs ht W R hr x hx
  apply le_of_tendsto hx
  filter_upwards [Ioc_mem_nhdsGT hs] with a ha
  obtain ⟨_,hi,hb⟩ := he g hg a s ha.1 ha.2 ht
  change IntervalIntegrable (fisherCost g) volume a s at hi
  change (∫ r in a..s, fisherCost g r) ≤ B at hb
  have h₁ : IntervalIntegrable (fun r => massCost α T + fisherCost g r) volume a s :=
    IntervalIntegrable.add intervalIntegrable_const hi
  have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.2 enorm_ne_top).mp (h₁.const_mul (-C))
  have hw : ContinuousOn W (Icc a s) :=
    fun r h => (hr r ⟨ha.1.trans_le h.1,h.2⟩).1.continuousAt.continuousWithinAt
  have h₃ := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := R) ha.2 hw
    (fun r h => (hr r ⟨ha.1.trans h.1,h.2.le⟩).1.hasDerivWithinAt) h₂
    (fun r h => (hr r ⟨ha.1.trans h.1,h.2.le⟩).2)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,smul_eq_mul] at h₃
  have h₄ := add_le_add
    (mul_le_mul_of_nonneg_right ((sub_le_self s ha.1.le).trans ht) hm) hb
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄ hC.le]

end FengWangKac.ShortLog
