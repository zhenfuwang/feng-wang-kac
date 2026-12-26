import FengWangKac.SharpFirstFlow

/-! # The frozen reference law and its integrable majorant -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace FengWangKac.Sharp.First

variable {f : ℝ → Velocity → ℝ} {J : ℝ → Velocity → Velocity} {ψ : ℝ → Velocity → ℝ}
  {T : ℝ}

theorem Flow.reference (h : Flow f J) (k : TestFamily ψ T) :
    FrozenLaw f ψ (fun s r => referenceRate (J s) (ψ r)) T := by
  obtain ⟨m,hm,hf,hJ⟩ := h.bounds
  obtain ⟨G,H,hb⟩ := k.bounds
  let C := ∫ v, G * m v
  have hd (s) (hs : 0 < s) (r) (hr : r ∈ Ioc 0 T) (v : Velocity) :
      ‖⟪gradient (ψ r) v,J s v⟫_ℝ‖ ≤ G * m v := by
    have hg := (hb r hr).gradient v
    rw [weight_gradient] at hg
    refine (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hJ s hs v).2 (hb r hr).gradient_nonneg
  have he (s) (hs : 0 < s) (r) (hr : r ∈ Ioc 0 T) :
      ‖referenceRate (J s) (ψ r)‖ ≤ C := by
    rw [referenceRate,norm_neg]
    exact norm_integral_le_of_norm_le (hm.const_mul G) (ae_of_all _ (hd s hs r hr))
  constructor
  · intro a b ha hab hT
    have hu : b ∈ Ioc 0 T := ⟨ha.trans_lt hab,hT⟩
    have hc := (k.smooth b hu).continuous
    obtain ⟨L,hL⟩ := (k.compact b hu).exists_bound_of_continuous hc
    let X := fun s => ∫ v, ψ b v * f s v
    have ht : ContinuousOn X (Icc a b) := by
      refine continuousOn_of_dominated (F := fun s v => ψ b v * f s v)
        (fun s hs => (hc.mul (h.space _ (ha.trans hs.1))).aestronglyMeasurable) ?_
        (hm.const_mul L) ?_
      · intro s hs
        filter_upwards with v
        rw [norm_mul]
        exact mul_le_mul (hL v) (hf s (ha.trans hs.1) v) (norm_nonneg _)
          ((norm_nonneg _).trans (hL v))
      · filter_upwards with v
        exact continuousOn_const.mul ((h.time v).mono (fun _ hu' => ha.trans hu'.1))
    have hx (s) (hs : s ∈ Ioo a b) : HasDerivAt X (referenceRate (J s) (ψ b)) s :=
      h.derivative (k.smooth b hu) (k.compact b hu) (ha.trans_lt hs.1)
    have hi : IntegrableOn (fun s => referenceRate (J s) (ψ b)) (Ioc a b) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      refine (integrableOn_const (C := C)
        (measure_Ioo_lt_top (a := a) (b := b) (μ := volume)).ne).mono' ?_ ?_
      · refine (measurable_deriv X).aestronglyMeasurable.congr ?_
        exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs => (hx s hs).deriv
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact he s (ha.trans_lt hs.1) b hu
    refine ⟨hi,?_⟩
    rw [← intervalIntegral.integral_of_le hab.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le ht hx
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hi)
  · refine ⟨fun _ => C,integrableOn_const measure_Ioc_lt_top.ne,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    refine ⟨ContinuousOn.neg ?_,he s hs.1⟩
    refine continuousOn_of_dominated
      (F := fun r v => ⟪gradient (ψ r) v,J s v⟫_ℝ)
      (fun r hr => (reference_ibp (h.regular s hs.1) (k.smooth r hr)
        (k.compact r hr)).1.aestronglyMeasurable)
      (fun r hr => ae_of_all _ (hd s hs.1 r hr)) (hm.const_mul G) ?_
    filter_upwards with v
    exact (k.continuous v).inner continuousOn_const

end FengWangKac.Sharp.First
