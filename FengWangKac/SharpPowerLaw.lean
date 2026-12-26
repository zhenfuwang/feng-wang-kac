import FengWangKac.SharpPowerEvolution

/-!
# The unnormalized power chain rule on energy sublevels

The hypotheses on the particle path are the weak Kac equation, the
Gaussian bounds, the component Fisher bounds and the absolute entropy
dissipation estimate. No smoothness of the particle path is used.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.Sharp.PowerLocal

variable {N : ℕ} {F G w : ℝ → Configuration N → ℝ}
  {A U : ℝ → Configuration N → Configuration N}
  {l L T a M B D : ℝ} {K : Set (Configuration N)} {p v : ℝ → ℝ}

private theorem budget_time
    (hj : IntervalIntegrable (fun s => dissipation (F s) (A s)) volume 0 T)
    (K : Set (Configuration N)) (a M : ℝ) :
    IntervalIntegrable (fun s => budget K a M (F s) (A s)) volume 0 T :=
  (IntervalIntegrable.add intervalIntegrable_const
    (hj.const_mul ((N:ℝ) / a))).const_mul (constant M)

private theorem loss_time (hT : 0 ≤ T) (hF : Input F A l L T)
    (hG : PowerReference G U w T) (hp : Path p v T)
    (hj : IntervalIntegrable (fun s => dissipation (F s) (A s)) volume 0 T)
    (hsp : ∀ᵐ s ∂volume.restrict (Ioc 0 T), Spatial (F s) (G s) (A s) (U s) (w s) K D a M)
    (hk : lowEnergy B N ⊆ K) (hD : 0 ≤ D) :
    IntervalIntegrable (fun s => ∫ V in lowEnergy B N,
      costDensity (F s) (G s) (A s) (U s) (p s) V) volume 0 T := by
  have hi := budget_time hj K a M
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hi ⊢
  refine hi.mono' (cost_time_measurable hT hF hG hp _) ?_
  filter_upwards [hsp,ae_restrict_mem measurableSet_Ioc] with s hs ht
  have hr := hp.range _ (Ioc_subset_Icc_self ht)
  have h := hs.bound _ hr 0 (by simpa using hD)
  rw [Real.norm_eq_abs]
  refine abs_integral_le_integral_abs.trans ?_
  have hh := ae_restrict_of_ae_restrict_of_subset hk h
  refine (integral_mono_ae ((hs.cost _ hr).mono_set hk).abs
    (hs.major_integrable.mono_set hk) (hh.mono fun _ hV => hV.cost (A s))).trans ?_
  exact (setIntegral_mono_set hs.major_integrable
    (ae_of_all _ (major_nonneg _ _)) (Eventually.of_forall fun _ => @hk _)).trans hs.major_bound

theorem rate_time (hF : Input F A l L T) (hG : PowerReference G U w T)
    (hn : 0 < N) (hT : 0 ≤ T) (hp : Path p v T) (hd : ∀ s ∈ Icc 0 T, ‖v s‖ ≤ D)
    (hj : IntervalIntegrable (fun s => dissipation (F s) (A s)) volume 0 T)
    (ha : Area F G U w T K D a M)
    (hsp : ∀ᵐ s ∂volume.restrict (Ioc 0 T), Spatial (F s) (G s) (A s) (U s) (w s) K D a M)
    (hK : IsCompact K) (hk : lowEnergy (B + 1) N ⊆ K)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let Y := fun s => ∫ V in lowEnergy B N, powerRateDensity (F s) (G s)
      (A s - U s) (U s) (w s) (p s) (v s) V
    IntervalIntegrable Y volume 0 t ∧ (∫ s in (0:ℝ)..t, Y s) =
      truncatedPower (F t) (G t) B (p t) - truncatedPower (F 0) (G 0) B (p 0) := by
  let X := fun n s => evolution (tsupport (mask B n)) (mask B n) (F s) (G s) (A s)
    (w s) (p s) (v s)
  let C := fun s => 2 * budget K a M (F s) (A s) + 1
  have hc : IntegrableOn C (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (((budget_time hj K a M).const_mul 2).add intervalIntegrable_const)
  have hl := (low_sub B N).trans hk
  have he (s) (h : s ∈ Icc 0 T) := spatial_endpoint hn hl (ha.moment s h _ (hp.range _ h)) hk
  refine limit_time (X := X) ht hc ((he t ht).sub (he 0 (left_mem_Icc.mpr hT))) ?_ ?_ ?_
  · filter_upwards with n
    have hm : IsCompact (tsupport (mask (N := N) B n)) :=
      hK.of_isClosed_subset (isClosed_tsupport _) ((mask_support hn B n).trans hk)
    exact local_law hF hG hp (mask_smooth B n) hm (Subset.refl _)
      (localEntropyWeight_distinct (ramp B N n) n) ht
  · have hx : Tendsto (fun n => ∫ V in K, constant M * diagonalEnergy n V) atTop (𝓝 0) := by
      simpa only [diagonalEnergy,integral_const_mul,mul_zero] using
        (diagonalCutoff_energy_tendsto hK).const_mul (constant M)
    filter_upwards [hx.eventually (gt_mem_nhds zero_lt_one)] with n hn'
    filter_upwards [hsp,ae_restrict_mem measurableSet_Ioc] with s hs ht'
    have h' := Ioc_subset_Icc_self ht'
    unfold X
    rw [evolution_eq hG ht' hs hK hk hn (hp.range _ h') (hd _ h') n]
    exact (hs.production_limit hK hl (hp.range _ h') (hd _ h')).2.2 n hn'.le
  · filter_upwards [hsp,ae_restrict_mem measurableSet_Ioc] with s hs ht'
    have h' := Ioc_subset_Icc_self ht'
    refine (hs.production_limit hK hl (hp.range _ h') (hd _ h')).2.1.congr fun n => ?_
    exact (evolution_eq hG ht' hs hK hk hn (hp.range _ h') (hd _ h') n).symm

theorem balance (hF : Input F A l L T) (hG : PowerReference G U w T)
    (hc : ReferenceCost U T) (hn : 0 < N) (hT : 0 ≤ T)
    (hi : ∀ᵐ s ∂volume.restrict (Ioc 0 T), Integrable (dissipationDensity (F s) (A s)))
    (hj : IntervalIntegrable (fun s => dissipation (F s) (A s)) volume 0 T)
    (B : ℝ) : PowerBalance F G (A - U) U w B (powerMax l L) T := by
  have hK := lowEnergy_isCompact (B + 1) N
  have hk := low_sub B N
  have hr (q : ℝ) (hq : q ∈ Ioc 1 (powerMax l L)) : q ∈ Icc 1 2 :=
    ⟨hq.1.le,hq.2.trans (powerMax_le_two _ _)⟩
  constructor
  · obtain ⟨a,M,ha⟩ := area hF hG hc hK (le_refl 0)
    filter_upwards [spatial_ae hF hG le_rfl ha hn hK hi] with s hs q hq
    exact ⟨(hs.cost q (hr q hq)).mono_set hk,(hs.defect q (hr q hq)).mono_set hk⟩
  · intro p v hp hv hv'
    have hpath : Path p v T := ⟨fun t ht => hr _ (hp _ ht),hv,hv'⟩
    obtain ⟨D,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn hv'
    have hD := (norm_nonneg _).trans (hd 0 (left_mem_Icc.mpr hT))
    obtain ⟨a,M,ha⟩ := area hF hG hc hK hD
    have hsp := spatial_ae hF hG hD ha hn hK hi
    have he := fun t (ht : t ∈ Icc 0 T) => rate_time hF hG hn hT hpath hd hj ha hsp hK
      (B := B) (Subset.refl _) ht
    refine ⟨(he T (right_mem_Icc.mpr hT)).1, loss_time hT hF hG hpath hj hsp hk hD,?_⟩
    intro t ht
    exact (sub_eq_iff_eq_add'.mp (he t ht).2.symm)

end FengWangKac.Sharp.PowerLocal
