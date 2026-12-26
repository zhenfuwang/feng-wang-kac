import FengWangKac.ShortLogSpatial
import FengWangKac.ShortHeatTime

/-! # The integrated lower bound and its two heat-flow costs -/

noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace

namespace FengWangKac.ShortLog
open ShortHeat

variable {f g : Velocity → ℝ} {M α s T c C b : ℝ}

theorem fourth_bound (hg : Admissible α g) (hα : 0 < α) (hs : 0 < s) (ht : s ≤ T) :
    Integrable (fun v => ShortHeat.weight v * flow g s v) ∧
      (∫ v, ShortHeat.weight v * flow g s v) ≤ ∫ v, moment α T v := by
  have he (v) : ShortHeat.weight v * flow g s v ≤ moment α T v := by
    apply mul_le_mul_of_nonneg_left _ (ShortHeat.weight_pos _).le
    refine le_trans ?_ (hg.root_bound hα hs ht v)
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_of_le_one_right (hg.flow_pos hs v).le (hg.flow_le_one hα hs v)
  have hi := moment_integrable hα (hs.trans_le ht)
  have hw : Integrable (fun v => ShortHeat.weight v * flow g s v) := by
    refine hi.mono' (weight_diff.continuous.mul (flow_space hg.integrable hs).continuous
      |>.aestronglyMeasurable) ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (ShortHeat.weight_pos v).le (hg.flow_pos hs v).le)]
    exact he v
  exact ⟨hw,integral_mono hw hi he⟩

theorem Growth.integrated (h : Growth f M) (hl : lower f c C)
    (hg : Admissible α g) (hα : 0 < α) (hs : 0 < s) (hb : |b| ≤ 1) :
    c * (∫ v, cost f v * flow g s v) -
        C * ((∫ v, ShortHeat.weight v * flow g s v) + ∫ v, weightedFisher g s v) ≤
      ∫ v, rate f g s b v := by
  have hd := flow_space hg.integrable hs
  have hd' := gradient_space hg.integrable hs
  have hE := hg.estimates hα hs (show s ∈ Icc s s from ⟨le_rfl,le_rfl⟩)
  have hi := product_integrable M hα hs s
  have hi' : Integrable (fun v => envelope s α s v * (M * bracket v ^ 2)) := by
    simp_rw [mul_comm (envelope s α s _)]
    exact hi
  obtain ⟨h₁,e₁⟩ := div_integral hd h.flux_diff
    (fun v => ⟨(hE v).value,(hE v).grad⟩) (fun v => ⟨h.flux v,h.derivative v⟩) hi'
  obtain ⟨h₂,e₂⟩ := div_integral h.log_diff hd'
    (fun v => ⟨h.log v,h.score v⟩) (fun v => ⟨(hE v).grad,(hE v).hess⟩) hi
  have hu := h.cost_integrable hg hα hs
  have hv := (fourth_bound hg hα hs le_rfl).1
  have hw := hg.fisher_integrable hα hs
  have hr := h.rate_integrable hg hα hs hb
  have hav : Integrable (fun v => ShortHeat.weight v * flow g s v + weightedFisher g s v) := hv.add hw
  have har : Integrable (fun v => rate f g s b v - velocityDivergence (fun x =>
      flow g s x • meanFlux f x) v) := hr.sub h₁
  have hm := integral_mono ((hu.const_mul c).sub (hav.const_mul C))
    (har.sub (h₂.const_mul b)) (fun v => by
      simp only [Pi.sub_apply,weightedFisher_eq]
      exact lower_rate hl h.log_diff h.flux_diff hd hd' hb v (hg.flow_pos hs v))
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (hu.const_mul c) (hav.const_mul C),integral_const_mul,
    integral_const_mul,integral_add hv hw,integral_sub har (h₂.const_mul b),
    integral_sub hr h₁,integral_const_mul,e₁,e₂,mul_zero,sub_zero,sub_zero] at hm
  exact hm

end FengWangKac.ShortLog
