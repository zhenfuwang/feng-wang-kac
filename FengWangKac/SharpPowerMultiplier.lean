import FengWangKac.SharpPowerPair

/-!
# Uniform control of the power-test multipliers

The density ranges in a compact subinterval of the positive axis and
the exponent q ranges in [0,1]. One common constant therefore controls
both the power and its derivative with respect to density.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace FengWangKac.Sharp.PowerLocal
open KacPairLimit

variable {N : ℕ} {F χ : Configuration N → ℝ} {K : Set (Configuration N)}
  {a C R q : ℝ}

theorem multiplier_bounds (ha : 0 < a) (C : ℝ) :
    ∃ M > (0 : ℝ), ∀ x ∈ Icc a C, ∀ q ∈ Icc 0 1, |q * x ^ (q - 1 : ℝ)| ≤ M ∧ |x ^ q| ≤ M := by
  let S := Icc a C ×ˢ Icc (0:ℝ) 1
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have h₁ : ContinuousOn (fun z : ℝ × ℝ => z.2 * z.1 ^ (z.2 - 1)) S :=
    continuousOn_snd.mul (continuousOn_fst.rpow (continuousOn_snd.sub continuousOn_const)
      fun _ hx => Or.inl (ha.trans_le hx.1.1).ne')
  have h₂ : ContinuousOn (fun z : ℝ × ℝ => z.1 ^ z.2) S :=
    continuousOn_fst.rpow continuousOn_snd fun _ hx => Or.inl (ha.trans_le hx.1.1).ne'
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn h₁
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn h₂
  refine ⟨max 1 (max A B),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x hx q hq
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact ⟨(hA (x,q) ⟨hx,hq⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hB (x,q) ⟨hx,hq⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem multipliers {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ x ∈ Icc a C, ∀ q ∈ Icc 0 1, |q * x ^ (q - 1 : ℝ)| ≤ M ∧ |x ^ q| ≤ M)
    (hq : q ∈ Icc 0 1) (hR : 0 ≤ R) (hK : IsCompact K)
    (hχ : Continuous χ) (hk : tsupport χ ⊆ K) (hu : ∀ V, ‖χ V‖ ≤ R)
    (hi : Integrable F) (hp : ∀ᵐ V ∂volume, 0 < F V)
    (hb : ∀ n, ∀ V ∈ K, particleMollify n F V ∈ Icc a C) :
    Multiplier (fun n => first χ q (particleMollify n F)) (first χ q F) (R * M) ∧
      Multiplier (fun n => second K q (particleMollify n F)) (second K q F) M := by
  constructor
  · constructor
    · intro n
      have hx := (particleMollify_smooth hi.locallyIntegrable n).continuous.measurable
      exact (hχ.measurable.mul (measurable_const.mul (hx.pow_const _))).aemeasurable
    · intro n
      filter_upwards with V
      by_cases hv : V ∈ K
      · rw [first,abs_mul]
        exact mul_le_mul (hu V) (hm _ (hb n V hv) q hq).1 (abs_nonneg _) hR
      · have hz := image_eq_zero_of_notMem_tsupport (show V ∉ tsupport χ from fun x => hv (hk x))
        rw [first,hz,zero_mul,abs_zero]
        positivity
    · filter_upwards [hp,particleMollify_ae_tendsto hi.locallyIntegrable] with V hv he
      exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
        (he.rpow_const (Or.inl hv.ne')))
  constructor
  · intro n
    have hx := (particleMollify_smooth hi.locallyIntegrable n).continuous.measurable
    exact ((hx.pow_const q).indicator hK.measurableSet).aemeasurable
  · intro n
    filter_upwards with V
    by_cases hv : V ∈ K
    · rw [second,indicator_of_mem hv]
      exact (hm _ (hb n V hv) q hq).2
    · rw [second,indicator_of_notMem hv,abs_zero]
      exact hM
  · filter_upwards [hp,particleMollify_ae_tendsto hi.locallyIntegrable] with V hv he
    by_cases h : V ∈ K
    · simp only [second,indicator_of_mem h]
      exact he.rpow_const (Or.inl hv.ne')
    · simp only [second,indicator_of_notMem h]
      exact tendsto_const_nhds

end FengWangKac.Sharp.PowerLocal
