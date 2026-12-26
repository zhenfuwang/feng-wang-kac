import FengWangKac.CompactMassTest

/-!
# Conservation of mass by exhaustion with compact tests

Use a single smooth function of compact support, equal to one near the
origin, evaluated at r times the velocity. The spatial gradient costs
a factor r. Uniform integrability of the flux norms on bounded time
intervals thus gives a bound on the entire mass increment tending to
zero with r. The mean value theorem requires only continuity at time zero.
-/

noncomputable section

open MeasureTheory Real Metric Filter Set
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac

private def massCutoff (r : ℝ) (v : Velocity) := fluxCutoff 2 (r • v)

private theorem massCutoff_zero (v : Velocity) : massCutoff 0 v = 1 := by
  unfold massCutoff
  rw [zero_smul]
  exact fluxCutoff_one (by norm_num [bracket])

private theorem massCutoff_smooth (r : ℝ) : ContDiff ℝ 1 (massCutoff r) :=
  ((fluxCutoff_smooth 2).of_le (by simp)).comp (contDiff_const.smul contDiff_id)

private theorem baseCutoff_compact : HasCompactSupport (fluxCutoff 2) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * 2 : ℝ))
  intro v hv
  rw [mem_closedBall,dist_zero_right]
  exact (norm_le_bracket v).trans (le_of_not_gt fun hv' =>
    hv (fluxCutoff_zero (by norm_num : (0 : ℝ) < 2) hv'.le))

private theorem massCutoff_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (massCutoff r) :=
  baseCutoff_compact.comp_homeomorph (Homeomorph.smulOfNeZero r hr.ne')

private theorem massCutoff_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ v,
    ‖gradient (massCutoff r) v‖ ≤ C * r := by
  obtain ⟨C,hC⟩ := (baseCutoff_compact.fderiv ℝ).exists_bound_of_continuous
    ((fluxCutoff_smooth 2).continuous_fderiv (by simp))
  refine ⟨C,(norm_nonneg _).trans (hC 0), fun r hr v => ?_⟩
  let L := r • ContinuousLinearMap.id ℝ Velocity
  have hD : fderiv ℝ (massCutoff r) v = (fderiv ℝ (fluxCutoff 2) (r • v)).comp L :=
    (((fluxCutoff_smooth 2).differentiable (by simp) (r • v)).hasFDerivAt.comp v L.hasFDerivAt).fderiv
  rw [gradient,LinearIsometryEquiv.norm_map,hD]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hC _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC 0)))
  rw [show L = r • ContinuousLinearMap.id ℝ Velocity from rfl,
    norm_smul,ContinuousLinearMap.norm_id,mul_one,Real.norm_of_nonneg hr.le]

variable {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {A α : ℝ}

private def truncatedMass (f : ℝ → Velocity → ℝ) (t r : ℝ) :=
  ∫ v, massCutoff r v * f t v

private theorem truncatedMass_continuous (h : IsClassicalLandauSolution f σ)
    (hα : 0 < α) (hg : ∀ t, 0 ≤ t → ∀ᵐ v ∂volume, f t v ≤ A * exp (-α * ‖v‖ ^ 2)) :
    ContinuousOn (Function.uncurry (truncatedMass f)) (Ici 0 ×ˢ univ) := by
  have hc (t : ℝ) (ht : 0 ≤ t) : Continuous (f t) :=
    continuousOn_univ.mp (h.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht,mem_univ _⟩))
  refine continuousOn_of_dominated
    (F := fun z : ℝ × ℝ => fun v => massCutoff z.2 v * f z.1 v)
    (fun z hz => ((massCutoff_smooth z.2).continuous.mul (hc _ hz.1)).aestronglyMeasurable)
    ?_ ((gaussian_integrable_velocity hα).const_mul A) ?_
  · intro z hz
    filter_upwards [hg _ hz.1] with v hv
    have hx : 0 ≤ massCutoff z.2 v := fluxCutoff_nonneg _ _
    rw [Real.norm_of_nonneg (mul_nonneg hx (h.nonneg _ hz.1 v))]
    exact (mul_le_of_le_one_left (h.nonneg _ hz.1 v) (fluxCutoff_le_one _ _)).trans hv
  · filter_upwards with v
    have hx : Continuous (fun z : ℝ × ℝ => massCutoff z.2 v) :=
      (fluxCutoff_smooth 2).continuous.comp (continuous_snd.smul continuous_const)
    exact hx.continuousOn.mul (h.continuous.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun _ hz => ⟨hz.1,mem_univ _⟩))

private theorem scalar_change {m : ℝ → ℝ} {T L : ℝ} (hT : 0 < T)
    (hc : ContinuousOn m (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, ∃ d : ℝ, HasDerivAt m d s ∧ ‖d‖ ≤ L) :
    |m T - m 0| ≤ L * T := by
  have hdiff : DifferentiableOn ℝ m (Ioo 0 T) := by
    intro s hs
    obtain ⟨_,hd',_⟩ := hd s hs
    exact hd'.differentiableAt.differentiableWithinAt
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope m hT hc hdiff
  obtain ⟨d,hd',hle⟩ := hd s hs
  rw [← hd'.deriv,he,Real.norm_eq_abs,sub_zero,abs_div,abs_of_pos hT] at hle
  exact (div_le_iff₀ hT).mp hle

private theorem time_section {M : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry M) (Ici 0 ×ˢ univ)) (T r : ℝ) :
    ContinuousOn (fun s => M s r) (Icc 0 T) :=
  hc.comp (show Continuous (fun t : ℝ => (t,r)) from continuous_id.prodMk continuous_const).continuousOn
    (fun _ h => ⟨h.1,mem_univ _⟩)

private theorem parameter_section {M : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry M) (Ici 0 ×ˢ univ)) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (M s) :=
  continuousOn_univ.mp (hc.comp (show Continuous (fun r : ℝ => (s,r)) from
    continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hs,mem_univ _⟩))

private theorem truncatedMass_change
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (he : ∀ t, 0 < t → LandauFluxEquationAt f t)
    (hx : ∀ t, 0 < t → ContDiff ℝ 1 (landauMassFlux (f t)))
    (hc : ContinuousOn (Function.uncurry (truncatedMass f)) (Ici 0 ×ˢ univ))
    {T K C : ℝ} (hT : 0 < T)
    (hi : ∀ t ∈ Ioc 0 T, Integrable (landauMassFlux (f t)) ∧
      (∫ v, ‖landauMassFlux (f t) v‖) ≤ K)
    (hC : 0 ≤ C) {r : ℝ} (hr : 0 < r) (hb : ∀ v, ‖gradient (massCutoff r) v‖ ≤ C * r) :
    |truncatedMass f T r - truncatedMass f 0 r| ≤ C * r * K * T := by
  refine scalar_change hT (time_section hc T r) ?_
  intro s hs'
  obtain ⟨ix,hle⟩ := hi s ⟨hs'.1,hs'.2.le⟩
  obtain ⟨idiv,hdiv⟩ := compact_mass_hasDerivAt hs he (massCutoff_smooth r).continuous
    (massCutoff_compact hr) hs'.1
  have hle' := integral_compact_divergence_le (X := landauMassFlux (f s)) (χ := massCutoff r)
    (massCutoff_smooth r) (massCutoff_compact hr) hb (hx s hs'.1) ix idiv
  exact ⟨_,hdiv,hle'.trans (mul_le_mul_of_nonneg_left hle (by positivity))⟩

private theorem scalar_limit {M : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry M) (Ici 0 ×ˢ univ)) {T : ℝ} (hT : 0 ≤ T)
    {C K : ℝ} (hb : ∀ r : ℝ, 0 < r → |M T r - M 0 r| ≤ C * r * K * T) :
    M T 0 = M 0 0 := by
  have hlim (s : ℝ) (hs : 0 ≤ s) : Tendsto (M s) (𝓝[>] 0) (𝓝 (M s 0)) :=
    (parameter_section hc hs).continuousWithinAt
  have hlim' : Tendsto (fun r => C * r * K * T) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hl : Continuous (fun r => C * r * K * T) := by fun_prop
    simpa using (hl.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hbound : |M T 0 - M 0 0| ≤ 0 := by
    apply le_of_tendsto_of_tendsto ((hlim T hT).sub (hlim 0 le_rfl)).abs hlim'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hb r hr
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hbound)

/-- Mass conservation from a locally uniform L¹ flux bound. The initial
time is included by continuity of the compactly tested equation. -/
theorem mass_of_integrable_flux (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (_hA : 0 < A) (hα : 0 < α)
    (hg : ∀ t, 0 ≤ t → ∀ᵐ v ∂volume, f t v ≤ A * exp (-α * ‖v‖ ^ 2))
    (hm : (∫ v, f 0 v) = 1)
    (he : ∀ t, 0 < t → LandauFluxEquationAt f t)
    (hx : ∀ t, 0 < t → ContDiff ℝ 1 (landauMassFlux (f t)))
    (hi : ∀ T : ℝ, 0 < T → ∃ K : ℝ, ∀ t ∈ Ioc 0 T,
      Integrable (landauMassFlux (f t)) ∧ (∫ v, ‖landauMassFlux (f t) v‖) ≤ K) :
    ∀ t, 0 ≤ t → (∫ v, f t v) = 1 := by
  intro T hT
  rcases hT.eq_or_lt with rfl | hT
  · exact hm
  obtain ⟨K,hK⟩ := hi T hT
  obtain ⟨C,hC,hb⟩ := massCutoff_bound
  have hc := truncatedMass_continuous h hα hg
  have heq := scalar_limit (M := truncatedMass f) hc hT.le (C := C) (K := K)
    (fun r hr => truncatedMass_change hs he hx hc hT hK hC hr (hb r hr))
  simp only [truncatedMass,massCutoff_zero,one_mul] at heq
  exact heq.trans hm

end FengWangKac
