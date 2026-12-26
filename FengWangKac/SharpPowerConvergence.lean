import FengWangKac.SharpPowerPath

/-!
# Convergence of the regularized moments and explicit source terms
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac.Sharp.PowerLocal

variable {N : ℕ} {F G w : ℝ → Configuration N → ℝ}
  {U : ℝ → Configuration N → Configuration N} {T M s : ℝ}
  {K : Set (Configuration N)} {χ : Configuration N → ℝ} {p v : ℝ → ℝ}

theorem spatial_limit (hG : PowerReference G U w T) (hK : IsCompact K)
    (hχ : Continuous χ) (hf : Bounds K χ F G w p v T M)
    (hs : s ∈ Icc 0 T) (hi : Integrable (F s)) (hp : ∀ᵐ V ∂volume, 0 < F s V) :
    Tendsto (fun n => spatial K χ (particleMollify n (F s)) (G s) (p s)) atTop
      (𝓝 (spatial K χ (F s) (G s) (p s))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_
    (integrableOn_const hK.measure_ne_top) ?_ ?_
  · intro n
    exact (moment_cont hχ.continuousOn
      (particleMollify_smooth hi.locallyIntegrable n).continuous.continuousOn
      (hG.space _ hs).continuousOn continuousOn_const (hf.lower s hs n)
      (fun V _ => hG.pos s hs V)).aestronglyMeasurable hK.measurableSet
  · exact fun n => (ae_restrict_mem hK.measurableSet).mono (hf.value _ hs n)
  · filter_upwards [ae_restrict_of_ae hp,
      ae_restrict_of_ae (particleMollify_ae_tendsto hi.locallyIntegrable)] with V hV h
    have hg := hG.pos s hs V
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
      ((h.div_const (G s V)).rpow_const (Or.inl (div_pos hV hg).ne')))

theorem forcing_limit (hG : PowerReference G U w T) (hK : IsCompact K)
    (hχ : Continuous χ) (hf : Bounds K χ F G w p v T M)
    (hs : s ∈ Ioc 0 T) (hi : Integrable (F s)) (hp : ∀ᵐ V ∂volume, 0 < F s V) :
    let H := fun n => forcing K χ (particleMollify n (F s)) (G s) (w s) (p s) (v s)
    IntegrableOn (fun V => source (χ V) (F s V) (G s V) (p s) (v s) (w s V)) K ∧
    Tendsto H atTop (𝓝 (forcing K χ (F s) (G s) (w s) (p s) (v s))) ∧
    ∀ n, |H n| ≤ M * volume.real K := by
  let Z := fun n V => source (χ V) (particleMollify n (F s) V) (G s V) (p s) (v s) (w s V)
  let Y := fun V => source (χ V) (F s V) (G s V) (p s) (v s) (w s V)
  have h' := Ioc_subset_Icc_self hs
  have hm (n) : AEStronglyMeasurable (Z n) (volume.restrict K) :=
    (source_cont hχ.continuousOn
      (particleMollify_smooth hi.locallyIntegrable n).continuous.continuousOn
      (hG.space _ h').continuousOn continuousOn_const continuousOn_const
      (hG.rate s hs).continuousOn (hf.lower s h' n)
      (fun V _ => hG.pos s h' V)).aestronglyMeasurable hK.measurableSet
  have hb (n) : ∀ᵐ V ∂volume.restrict K, ‖Z n V‖ ≤ M :=
    (ae_restrict_mem hK.measurableSet).mono fun V hv => (hf.partials _ hs n V hv).2
  have ht : ∀ᵐ V ∂volume.restrict K, Tendsto (fun n => Z n V) atTop (𝓝 (Y V)) := by
    filter_upwards [ae_restrict_of_ae hp,
      ae_restrict_of_ae (particleMollify_ae_tendsto hi.locallyIntegrable)] with V hV h
    have hg := (div_pos hV (hG.pos s h' V)).ne'
    have hx := h.div_const (G s V)
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (hx.rpow_const (Or.inl hg)))).mul
      ((tendsto_const_nhds.mul (hx.log hg)).sub tendsto_const_nhds)
  have hi' : IntegrableOn (fun _ => M) K := integrableOn_const hK.measure_ne_top
  exact ⟨hi'.mono' (aestronglyMeasurable_of_tendsto_ae _ hm ht)
    ((ht.and (ae_all_iff.mpr hb)).mono fun _ h => le_of_tendsto' h.1.norm h.2),
    tendsto_integral_of_dominated_convergence _ hm hi' hb ht,
    fun n => norm_setIntegral_le_of_norm_le_const_ae hK.measure_lt_top (hb n)⟩

end FengWangKac.Sharp.PowerLocal
