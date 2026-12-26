import FengWangKac.KacRoundTimeRate
import FengWangKac.KacRoundBounds

/-!
# Time integration of bounded observables on a compact energy set

Spatial mollification makes the law continuous in time at every point. This
gives measurability of expectations without assuming a jointly measurable
representative of the original weak solution. A bounded measurable spatial
test suffices if it is continuous in time at each configuration.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace FengWangKac.IsWeakKacSolution

variable {N : ℕ} {F : ℝ → Configuration N → ℝ}

theorem intervalIntegrable_observable (hF : IsWeakKacSolution F)
    {K : Set (Configuration N)} (hK : IsCompact K)
    (hs : ∀ t, 0 ≤ t → Function.support (F t) ⊆ K)
    {C : ℝ} (hC : ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, F t V ≤ C)
    {φ : ℝ → Configuration N → ℝ} (hm : ∀ s, 0 < s → Measurable (φ s))
    (hc : ∀ V, ContinuousOn (fun s => φ s V) (Ioi 0))
    {B : ℝ} (hb : ∀ s, 0 < s → ∀ V ∈ K, |φ s V| ≤ B)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    IntervalIntegrable (fun s => ∫ V, φ s V * F s V) volume r t := by
  let X (n : ℕ) (s : ℝ) (V : Configuration N) := φ s V * roundMollify n (F s) V
  have hu (s : ℝ) (hs : 0 ≤ s) := (hF.nonneg s hs).and (hC s hs)
  have hx (n : ℕ) (s : ℝ) (hs : 0 < s) : Measurable (X n s) :=
    (hm s hs).mul (roundMollify_smooth (hF.integrable hs.le).locallyIntegrable n).continuous.measurable
  have hd (n : ℕ) (s : ℝ) (h : 0 < s) :
      ∀ᵐ V ∂volume.restrict K, ‖X n s V‖ ≤ B * C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with V hV
    have he := roundMollify_bounds (V := V) (hF.integrable h.le)
      ((hu s h.le).mono fun _ hw _ => hw) n
    unfold X
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg he.1]
    exact mul_le_mul (hb s h V hV) he.2 he.1 ((abs_nonneg _).trans (hb s h V hV))
  have ht := hr.trans hrt
  have hi : Integrable (fun _ : Configuration N => B * C) (volume.restrict K) :=
    integrableOn_const hK.measure_ne_top
  have hcont (n : ℕ) : ContinuousOn (fun s => ∫ V in K, X n s V) (Ioc r t) := by
    refine continuousOn_of_dominated (fun s hs => (hx n s (hr.trans_lt hs.1)).aestronglyMeasurable)
      (fun s hs => hd n s (hr.trans_lt hs.1)) hi (ae_of_all _ fun V => ?_)
    exact ((hc V).mono (fun _ h => hr.trans_lt h.1)).mul
      ((hF.continuous_roundMollify_time n V ht).mono
        fun _ h => ⟨hr.trans h.1.le,h.2⟩)
  have hlim : ∀ᵐ s ∂volume.restrict (Ioc r t),
      Tendsto (fun n => ∫ V in K, X n s V) atTop (𝓝 (∫ V, φ s V * F s V)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hv
    have h := hr.trans_lt hv.1
    have he : (∫ V in K, φ s V * F s V) = ∫ V, φ s V * F s V := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro V hn
      exact mul_eq_zero_of_right _ (by_contra fun hz => hn (hs s h.le hz))
    rw [← he]
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hx n s h).aestronglyMeasurable)
      hi (fun n => hd n s h) ?_
    filter_upwards [ae_restrict_of_ae (roundMollify_ae_tendsto
      (hF.integrable h.le).locallyIntegrable)] with V hV
    exact hV.const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrt]
  have hm' := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hcont n).aestronglyMeasurable measurableSet_Ioc) hlim
  refine (integrableOn_const (C := B) measure_Ioc_lt_top.ne).mono' hm' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hv
  have h := hr.trans_lt hv.1
  refine (norm_integral_le_of_norm_le ((hF.integrable h.le).const_mul B) ?_).trans_eq ?_
  · filter_upwards [hF.nonneg s h.le] with V hV
    by_cases hz : F s V = 0
    · simp [hz]
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hV]
    exact mul_le_mul_of_nonneg_right (hb s h V (hs s h.le hz)) hV
  · rw [integral_const_mul,hF.mass s h.le,mul_one]

end FengWangKac.IsWeakKacSolution
