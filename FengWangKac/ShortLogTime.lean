import FengWangKac.ShortLogSpatial

/-! # The moving heat scale in the Landau logarithmic test -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology

namespace FengWangKac.ShortLog
open ShortHeat

variable {u : ℝ → Velocity → ℝ} {g : Velocity → ℝ} {α s t b M : ℝ}
  {a : InitialBounds}

theorem Growth.log_integrable {f : Velocity → ℝ} (h : Growth f M)
    (hg : Admissible α g) (hα : 0 < α) (hs : 0 < s) :
    Integrable (fun v => logDensity f v * flow g s v) := by
  refine (product_integrable M hα hs s).mono'
    (h.log_diff.continuous.mul (flow_space hg.integrable hs).continuous).aestronglyMeasurable ?_
  filter_upwards with v
  rw [norm_mul]
  exact mul_le_mul (h.log _) (hg.estimates hα hs ⟨le_rfl,le_rfl⟩ v).value
    (norm_nonneg _) ((norm_nonneg _).trans (h.log _))

theorem pairing_time (h : LocalLandauInputs a u) (hg : Admissible α g)
    (hα : 0 < α) (ht : 0 < t) {φ : ℝ → ℝ} (hd : ∀ r, HasDerivAt φ b r)
    (hb : |b| ≤ 1) (hp : 0 < φ t) :
    HasDerivAt (fun r => ∫ v, logDensity (u r) v * flow g (φ r) v)
      (∫ v, rate (u t) g (φ t) b v) t := by
  obtain ⟨M,_,_,hm⟩ := growth h (mul_pos zero_lt_two ht)
  have ha := half_pos hp
  have hT := mul_pos zero_lt_two hp
  have hn : ∀ᶠ r in 𝓝 t, r ∈ Ioc 0 (2*t) ∧ φ r ∈ Icc (φ t/2) (2*φ t) :=
    Filter.Eventually.and (Ioc_mem_nhds ht (show t < 2*t by linarith))
      ((hd t).continuousAt.eventually (Icc_mem_nhds (show φ t/2 < φ t by linarith)
        (show φ t < 2*φ t by linarith)))
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hn
  have h₀ := hm t ht (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r v => logDensity (u r) v * flow g (φ r) v)
    (F' := fun r => rate (u r) g (φ r) b) hδ ?_ (h₀.log_integrable hg hα hp)
    (h₀.rate_integrable hg hα hp hb).aestronglyMeasurable ?_
    ((product_integrable M hα hT (φ t/2)).const_mul 2) ?_).2
  · filter_upwards [hn] with r hr
    exact ((hm r hr.1.1 hr.1.2).log_integrable hg hα (ha.trans_le hr.2.1)).aestronglyMeasurable
  · filter_upwards with v r hr
    have hu := hball hr
    exact (hm r hu.1.1 hu.1.2).rate_bound hg hα ha hu.2 hb v
  · filter_upwards with v r hr
    have hu := hball hr
    have h₁ := (h.divergence r hu.1.1).log_derivative
      ((h.space r hu.1.1).differentiable (by simp)) (h.pos r hu.1.1.le)
      (hm r hu.1.1 hu.1.2).flux_diff v
    have h₂ := (flow_time hg.integrable (ha.trans_le hu.2.1) v).comp r (hd r)
    convert h₁.mul h₂ using 1
    simp only [rate,logDensity,Function.comp_apply]
    ring

end FengWangKac.ShortLog
