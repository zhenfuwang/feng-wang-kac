import FengWangKac.BoltzmannHSLWindow

/-! # Positive gains accumulated on short time intervals -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


open HardRelaxation

def cost (K : ℝ) := exp (-K) * exp (-K) / (1 + K * exp K)

theorem cost_pos (hk : 0 ≤ K) : 0 < cost K := by unfold cost; positivity

namespace Window

theorem source (hu : Window u T C a E) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hm : Measurable f) (hf : ∀ r ∈ Icc s t, ∀ᵐ v : Velocity,
      f v ≤ Q sphereRate (u r) (u r) v + (‖v‖ + √E) * u r v) :
    ∀ᵐ v : Velocity, ∀ K, (‖v‖ + √E)*(t-s) ≤ K →
      (t-s)*f v ≤ (1 + K * exp K) * u t v := by
  have ha : MeasurableSet {p : ℝ × Velocity | f p.2 ≤ Q sphereRate (u p.1) (u p.1) p.2 +
      (‖p.2‖ + √E) * u p.1 p.2} :=
    measurableSet_le (hm.comp measurable_snd) ((measurable_Q _ hu.measurable).add
      ((measurable_snd.norm.add measurable_const).mul hu.measurable))
  have hb : ∀ᵐ v : Velocity, ∀ᵐ r ∂volume.restrict (Icc s t),
      f v ≤ Q sphereRate (u r) (u r) v + (‖v‖ + √E) * u r v := by
    apply (Measure.ae_ae_comm ha).mp
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hf r hr

  filter_upwards [hb,hu.interval,hu.translated,hu.persist] with v hv hi he hp K hK
  let V := ‖v‖ + √E
  have hV : 0 ≤ V := by unfold V; positivity
  have hn := hu.nonneg (t := t) ⟨hs.trans hst,ht⟩ v
  have hi' : IntervalIntegrable (fun r => Q sphereRate (u r) (u r) v) volume s t :=
    hi.mono_set (by rw [uIcc_of_le hst,uIcc_of_le hu.time]; exact Icc_subset_Icc hs ht)
  have ha' : (fun _ => f v - V * (exp K * u t v)) ≤ᵐ[volume.restrict (Icc s t)]
      (fun r => Q sphereRate (u r) (u r) v) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,hv] with r hr hv'
    have hk : V*(t-r) ≤ K := (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl hr.1) hV).trans hK
    have hr' := hp r t K (hs.trans hr.1) hr.2 ht hk
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hr'
    change f v ≤ _ + V * u r v at hv'
    linarith only [hv',mul_le_mul_of_nonneg_left hr' hV]
  have hg := intervalIntegral.integral_mono_ae_restrict hst intervalIntegrable_const hi' ha'
  rw [intervalIntegral.integral_const,smul_eq_mul] at hg
  have hcost := mul_le_mul_of_nonneg_right hK
    (show 0 ≤ exp K * u t v by positivity)
  change V*(t-s)*(exp K*u t v) ≤ _ at hcost
  linarith only [hg,hcost,he s t hs hst ht,hu.nonneg (t := s) ⟨hs,hst.trans ht⟩ v]

/-- Lower bounds on two compactly supported portions of the law may be multiplied
and passed through the gain. The constants only use the cost of the interval. -/
theorem kick (hu : Window u T C a E) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hf : Piece f R) (hg : Piece g R) (hR : 0 ≤ R)
    (hf' : f ≤ᵐ[volume] u s) (hg' : g ≤ᵐ[volume] u s) (hK : 0 ≤ K)
    (hk : (2*R + √E)*(t-s) ≤ K) :
    ∀ᵐ v : Velocity, (t-s) * cost K * gain f g v ≤ u t v := by
  have h : ∀ r ∈ Icc s t, ∀ᵐ v : Velocity,
      exp (-K) * exp (-K) * gain f g v ≤ Q sphereRate (u r) (u r) v + (‖v‖ + √E) * u r v := by
    intro r hr
    have hr' : r ∈ Icc 0 T := ⟨hs.trans hr.1,hr.2.trans ht⟩
    have hc := gain_comparison (hf.scale (exp_pos (-K)).le) (hg.scale (exp_pos (-K)).le)
      hR (hu.kinetic r hr') (hu.slice r) hu.decay hu.upper_pos (hu.upper r hr')
      (hu.persist_piece hs ht hf hR hf' hk hr) (hu.persist_piece hs ht hg hR hg' hk hr)
    simpa only [gain_scale] using hc
  have hm : Measurable (fun v => exp (-K) * exp (-K) * gain f g v) :=
    measurable_const.mul (gain_meas hf.measurable hg.measurable)
  filter_upwards [hu.source hs hst ht hm h] with v hv
  by_cases hv' : ‖v‖ ≤ 2*R
  · have hl := hv K ((mul_le_mul_of_nonneg_right (add_le_add hv' le_rfl)
      (sub_nonneg.mpr hst)).trans hk)
    rw [cost,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hl]
  rw [(gain_piece hf hg hR).support v (lt_of_not_ge hv'),mul_zero]
  exact hu.nonneg ⟨hs.trans hst,ht⟩ v

end Window

end HSL
end FengWangKac.Boltzmann
