import FengWangKac.SharpPowerFixed

/-!
# A cutoff-independent bound on the weighted dissipation

The normalization is restored by multiplying by the exponential of the
log moment. Both the moment and the integrated dissipation are bounded by
constants depending only on the original scalar parameters.
-/

noncomputable section
open Real Set MeasureTheory

namespace FengWangKac.Sharp

variable {C L p₀ T : ℝ} {Ψ D J I : ℝ → ℝ → ℝ}

theorem PowerEvolution.continuous (h : PowerEvolution C L p₀ T Ψ D J I)
    (hT : 0 ≤ T) {r : ℝ} (hr : r ∈ Ioc 1 p₀) :
    ContinuousOn (fun t => Ψ t r) (Icc 0 T) := by
  obtain ⟨hg,_,he,_⟩ := h.evolution (fun _ => r) (fun _ => 0) (fun _ _ => hr)
    (fun s _ => hasDerivAt_const s r) continuousOn_const
  have hc := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
  rw [uIcc_of_le hT] at hc
  exact (continuousOn_const.add hc).congr he

theorem PowerEvolution.weighted (h : PowerEvolution C L p₀ T Ψ D J I)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hp : 1 < p₀) (hu : p₀ ≤ 2) (hT : 0 ≤ T) :
    let r := fixedPower C p₀ T
    let z := exp (powerLogBound C L T)
    (∀ t ∈ Icc 0 T, exp (Ψ t r) ≤ z) ∧
      IntervalIntegrable (fun s => exp (Ψ s r) * (J s r / 4)) volume 0 T ∧
      (∫ s in (0:ℝ)..T, exp (Ψ s r) * (J s r / 4)) ≤
        z * powerDissipationBound C L p₀ T := by
  let r := fixedPower C p₀ T
  let z := exp (powerLogBound C L T)
  obtain ⟨hr,_,hu'⟩ := fixedPower_gap hC hp (right_mem_Icc.mpr hT)
  have hc : ContinuousOn (fun s => exp (Ψ s r)) (Icc 0 T) :=
    continuous_exp.comp_continuousOn (h.continuous hT ⟨hr,hu'⟩)
  have hz (t) (ht : t ∈ Icc 0 T) : exp (Ψ t r) ≤ z :=
    exp_le_exp.mpr (h.fixed hC hL hp hu ht).1
  obtain ⟨hi,hn,hb⟩ := h.fixed_dissipation hC hL hp hu hT
  have hm := hi.1.const_mul z
  have hl : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      ‖exp (Ψ s r) * (J s r / 4)‖ ≤ z * (J s r / 4) := by
    filter_upwards [hn,ae_restrict_mem measurableSet_Ioc] with s hs hs'
    have ha : 0 ≤ J s r / 4 := div_nonneg hs (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le ha)]
    exact mul_le_mul_of_nonneg_right (hz s (Ioc_subset_Icc_self hs')) ha
  have hi' := hm.mono'
    (((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
      hi.1.aestronglyMeasurable) hl
  refine ⟨hz,(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hi',?_⟩
  rw [intervalIntegral.integral_of_le hT]
  rw [intervalIntegral.integral_of_le hT] at hb
  refine (integral_mono_ae hi' hm
    (hl.mono fun _ hs => (le_abs_self _).trans hs)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (exp_pos _).le

end FengWangKac.Sharp
