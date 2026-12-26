import FengWangKac.ShortMiddlePath
import FengWangKac.KacDualDense
import FengWangKac.ParticleFisherSpace

/-!
# Continuity of expectations on a dominated particle path

Approximation by smooth compact tests in the common weighted L¹ space
is uniform in the particle time. A second parameter in a bounded
observable is then treated by dominated convergence.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.ShortMiddle.ParticlePath

open ParticleFisher

variable {N : ℕ} {L T : ℝ} {D : ℝ → Configuration N → ℝ}
  {φ ψ : Configuration N → ℝ}

private theorem smooth_test (h : ParticlePath L D) (hT : 0 ≤ T)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ContinuousOn (fun t => ∫ V, φ V * D t V) (Icc 0 T) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    (h.weak φ hφ hk T hT).1
  have hc := intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hi)
  refine ((continuousOn_const (c := ∫ V, φ V * D 0 V)).add hc).congr ?_
  intro t ht
  simpa only [intervalIntegral.integral_of_le ht.1] using (h.weak φ hφ hk t ht.1).2

private theorem law_iff (hL : 0 < L) :
    Integrable φ (law (majorant L)) ↔ Integrable (fun V => φ V * majorant L V) := by
  have hi := majorant_integrable (N := N) hL
  rw [law,integrable_withDensity_iff_integrable_smul₀' hi.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun V => ENNReal.toReal_ofReal (majorant_pos hL V).le, smul_eq_mul,
    mul_comm (majorant _ _)]

theorem integrate (h : ParticlePath L D)
    (hi : Integrable (fun V => φ V * majorant L V)) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun V => φ V * D t V) := by
  have hm : AEStronglyMeasurable φ volume := by
    refine (hi.aemeasurable.div (majorant_integrable h.pos).aemeasurable).aestronglyMeasurable.congr ?_
    filter_upwards with V
    exact mul_div_cancel_right₀ _ (majorant_pos h.pos V).ne'
  refine hi.norm.mono' (hm.mul (h.integrable _ ht).aestronglyMeasurable) ?_
  filter_upwards [h.le _ ht] with V hv
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hv.1,Real.norm_of_nonneg (majorant_pos h.pos V).le]
  exact mul_le_mul_of_nonneg_left hv.2 (norm_nonneg _)

theorem dist_le (h : ParticlePath L D) (hi : Integrable (fun V => φ V * majorant L V))
    (hj : Integrable (fun V => ψ V * majorant L V)) (t : ℝ) (ht : 0 ≤ t) :
    dist (∫ V, φ V * D t V) (∫ V, ψ V * D t V) ≤
      ∫ V, ‖φ V - ψ V‖ * majorant L V := by
  rw [dist_eq_norm,← integral_sub (h.integrate hi t ht) (h.integrate hj t ht)]
  refine norm_integral_le_of_norm_le ((hi.sub hj).norm.congr ?_) ?_
  · filter_upwards with V
    rw [Pi.sub_apply,← sub_mul,norm_mul,Real.norm_of_nonneg (majorant_pos h.pos V).le]
  · filter_upwards [h.le t ht] with V hv
    rw [← sub_mul,norm_mul,Real.norm_of_nonneg hv.1]
    exact mul_le_mul_of_nonneg_left hv.2 (norm_nonneg _)

theorem continuous_expectation (h : ParticlePath L D) (hT : 0 ≤ T)
    (hi : Integrable (fun V => φ V * majorant L V)) :
    ContinuousOn (fun t => ∫ V, φ V * D t V) (Icc 0 T) := by
  have hu := majorant_integrable (N := N) h.pos
  letI := finite_law hu
  have hg := (law_iff h.pos).mpr hi
  have ha : law (majorant (N := N) L) ≪ volume := withDensity_absolutelyContinuous _ _
  intro t ht
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨ψ,hψ,hk,hj,he⟩ := KacDual.smooth_dense ha (hg.toL1 φ) hε'
  have hd : (∫ V, ‖φ V - ψ V‖ * majorant L V) < ε/3 := by
    rw [← integral_law hu (ae_of_all _ fun V => (majorant_pos h.pos V).le)]
    rw [L1.dist_eq_integral_dist] at he
    refine lt_of_eq_of_lt (integral_congr_ae ?_) he
    filter_upwards [hg.coeFn_toL1,hj.coeFn_toL1] with V h₁ h₂
    rw [h₁,h₂,dist_eq_norm]
  have hm (r : ℝ) (hr : 0 ≤ r) := (h.dist_le hi ((law_iff h.pos).mp hj) r hr).trans_lt hd
  have hc := (h.smooth_test hT hψ hk t ht).tendsto
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp hc _ hε'] with r hr hr'
  refine (dist_triangle4 _ (∫ V, ψ V * D r V) (∫ V, ψ V * D t V) _).trans_lt ?_
  have h₁ := hm r hr.1
  have h₂ := hm t ht.1
  rw [dist_comm] at h₂
  exact (add_lt_add (add_lt_add h₁ hr') h₂).trans_eq (by ring)

end FengWangKac.ShortMiddle.ParticlePath
