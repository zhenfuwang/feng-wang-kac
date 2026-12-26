import FengWangKac.KacLocalTime

/-!
# Limits in the local particle entropy balance

The endpoint limit uses almost everywhere differentiation of convolutions.
For the time integral, eventual measurability and a common bound on the
integrated spatial rates suffice. No joint measurable choice of score is
required.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {F χ : Configuration N → ℝ} {K : Set (Configuration N)}

theorem localEntropy_mollify_tendsto (hi : Integrable F) (hχ : Continuous χ)
    (hs : Function.support χ ⊆ K) (hK : IsCompact K)
    {a C : ℝ} (hb : ∀ n, ∀ V ∈ K, particleMollify n F V ∈ Icc a C) :
    Tendsto (fun n => localEntropy χ (particleMollify n F)) atTop (𝓝 (localEntropy χ F)) := by
  simp_rw [localEntropy_eq_on hs]
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a) (b := C)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun V => ‖χ V‖ * M) ?_
    ((hχ.norm.continuousOn.integrableOn_compact hK).mul_const M) ?_ ?_
  · intro n
    exact (hχ.mul (continuous_mul_log.comp
      (particleMollify_smooth hi.locallyIntegrable n).continuous)).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem hK.measurableSet] with V hv
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ (hb n V hv)) (norm_nonneg _)
  · filter_upwards [ae_restrict_of_ae (particleMollify_ae_tendsto hi.locallyIntegrable)] with V hv
    exact tendsto_const_nhds.mul ((continuous_mul_log.tendsto _).comp hv)

theorem localEntropyTest_smooth {n : ℕ} (hχ : ContDiff ℝ ∞ χ)
    (hi : Integrable F) (hp : ∀ V, 0 < particleMollify n F V) :
    ContDiff ℝ ∞ (localEntropyTest χ n F) :=
  hχ.mul (((particleMollify_smooth hi.locallyIntegrable n).log
    (fun V => (hp V).ne')).add contDiff_const)

theorem localEntropyTest_support {n : ℕ} (hs : Function.support χ ⊆ K) :
    Function.support (localEntropyTest χ n F) ⊆ K := by
  intro V h
  exact hs (fun h' => h (by simp [localEntropyTest,h']))

namespace KacBump

theorem limit_time {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t)
    {X : ℕ → ℝ → ℝ} {Y : ℝ → ℝ} {b : ℕ → ℝ} {a B : ℝ}
    (hb : Tendsto b atTop (𝓝 a))
    (hi : ∀ᶠ n in atTop, IntervalIntegrable (X n) volume r t ∧ (∫ s in r..t, X n s) = b n)
    (hm : ∀ᶠ n in atTop, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), |X n s| ≤ B)
    (hl : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), Tendsto (fun n => X n s) atTop (𝓝 (Y s))) :
    IntervalIntegrable Y volume r t ∧ (∫ s in r..t, Y s) = a := by
  let μ := volume.restrict (Ioc r t)
  have hs : Ioc r t ⊆ Ioi 0 := fun _ h => hr.trans_lt h.1
  obtain ⟨m,h⟩ := eventually_atTop.1 (hi.and hm)
  let u := fun n => max n m
  have hu : Tendsto u atTop atTop := tendsto_atTop_mono (fun n => le_max_left n m) tendsto_id
  have hf (n : ℕ) := h (u n) (le_max_right _ _)
  have hg (n : ℕ) : AEStronglyMeasurable (X (u n)) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrt).mp (hf n).1.1).aestronglyMeasurable
  have hx (n : ℕ) : ∀ᵐ s ∂μ, ‖X (u n) s‖ ≤ B := by
    simpa only [Real.norm_eq_abs] using ae_restrict_of_ae_restrict_of_subset hs (hf n).2
  have hy : ∀ᵐ s ∂μ, Tendsto (fun n => X (u n) s) atTop (𝓝 (Y s)) :=
    (ae_restrict_of_ae_restrict_of_subset hs hl).mono fun _ h' => h'.comp hu
  have hB : Integrable (fun _ => B) μ := integrableOn_const (by simp [Real.volume_Ioc])
  have hlim := tendsto_integral_of_dominated_convergence _ hg hB hx hy
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrt,intervalIntegral.integral_of_le hrt]
  refine ⟨hB.mono' (aestronglyMeasurable_of_tendsto_ae _ hg hy) ?_,
    tendsto_nhds_unique hlim ((hb.comp hu).congr' ?_)⟩
  · filter_upwards [hy,ae_all_iff.mpr hx] with s h₁ h₂
    exact le_of_tendsto' h₁.norm h₂
  · filter_upwards with n
    simpa only [intervalIntegral.integral_of_le hrt] using (hf n).1.2.symm

end KacBump
end FengWangKac
