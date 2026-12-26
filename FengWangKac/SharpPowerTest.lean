import FengWangKac.SharpPowerPath

/-!
# Uniform control of the time-dependent spatial test
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac.Sharp.PowerLocal

open KacPairLimit

variable {N : ℕ} {G w : ℝ → Configuration N → ℝ}
  {U : ℝ → Configuration N → Configuration N} {T s : ℝ}
  {K : Set (Configuration N)} {χ : Configuration N → ℝ} {p v : ℝ → ℝ}

theorem multiplier_support (χ H : Configuration N → ℝ) (q : ℝ) :
    tsupport (multiplier χ H q) ⊆ tsupport χ := by
  apply closure_mono
  intro V h
  exact left_ne_zero_of_mul (left_ne_zero_of_mul h)

theorem multiplier_gradient (hG : PowerReference G U w T) (hs : s ∈ Ioc 0 T)
    (hχ : ContDiff ℝ ∞ χ) (q : ℝ) (i : Fin N) (V : Configuration N) :
    particleGradient (multiplier χ (G s) q) i V =
      (q * G s V ^ (1 - q)) • (particleGradient χ i V +
        (χ V * (1 - q)) • U s V i) := by
  have hd := (hG.smooth s hs).differentiable (by simp) V
  have hp := hG.pos s (Ioc_subset_Icc_self hs) V
  have hz : particleGradient (fun _ : Configuration N => q) i V = 0 := by
    simp [particleGradient,gradient]
  change particleGradient ((χ * fun _ => q) * fun W => G s W ^ (1 - q)) i V = _
  rw [particleGradient_mul ((hχ.differentiable (by simp) V).mul (differentiableAt_const _))
    (hd.rpow_const (Or.inl hp.ne')),particleGradient_rpow hd hp.ne',
    particleGradient_mul (hχ.differentiable (by simp) V) (differentiableAt_const _),
    hz, smul_zero, zero_add, Pi.mul_apply, hG.gradient s hs, smul_smul,
    smul_smul, rpow_sub_one hp.ne']
  field_simp
  module

theorem multiplier_bounds_uniform (hG : PowerReference G U w T) (hp : Path p v T)
    (hK : IsCompact K) (hχ : ContDiff ℝ ∞ χ) (hk : tsupport χ ⊆ K) :
    ∃ R ≥ (0:ℝ), ∃ S ≥ (0:ℝ), ∀ s ∈ Ioc 0 T,
      let β := multiplier χ (G s) (p s)
      ContDiff ℝ ∞ β ∧ tsupport β ⊆ K ∧ (∀ V, ‖β V‖ ≤ R) ∧
      ∀ i j, (∫ V, ‖cutoffField β i j V‖ ^ 2) ≤ S := by
  obtain ⟨b,hb,B,hB,hg,hw⟩ := hG.local_bounds K hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨M,hM,hm⟩ := compact_bounds zero_lt_one hb 1 B 1 0 0
  choose D hD using fun i => hK.exists_bound_of_continuousOn
    (contDiff_particleGradient hχ i).continuous.continuousOn
  let H := M * ((∑ i, |D i|) + |R| * B)
  refine ⟨|R| * M,by positivity,(H + H) ^ 2 * volume.real K,by positivity,?_⟩
  intro s hs
  have h := Ioc_subset_Icc_self hs
  have hq := hp.range s h
  let β := multiplier χ (G s) (p s)
  have hβ : tsupport β ⊆ K := (multiplier_support _ _ _).trans hk
  have hm' (V) (hv : V ∈ K) : ‖p s * G s V ^ (1 - p s)‖ ≤ M := by
    simpa only [coefficient,one_mul,Real.one_rpow,mul_one] using
      (hm 1 1 (G s V) (p s) 0 0 (by simp) (by simp) (hg s h V hv)
        hq (by simp) (by simp)).2.1
  have hr (V) (hv : V ∈ K) : ‖χ V‖ ≤ |R| := (hR V hv).trans (le_abs_self _)
  have hu (i) (V) (hv : V ∈ K) : ‖particleGradient β i V‖ ≤ H := by
    unfold β H
    rw [multiplier_gradient hG hs hχ, norm_smul]
    refine mul_le_mul (hm' V hv) ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      (norm_nonneg _) hM.le
    · exact ((hD i V hv).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i))
    · rw [norm_smul, norm_mul]
      have hq' : ‖1 - p s‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hq.1,hq.2]
      exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) hq').trans (hr V hv))
        ((hw s hs V hv).2 i) (norm_nonneg _) (abs_nonneg _)
  refine ⟨(hχ.mul contDiff_const).mul ((hG.smooth s hs).rpow_const_of_ne
    (fun V => (hG.pos _ h V).ne')), hβ, ?_, ?_⟩
  · intro V
    by_cases hv : V ∈ K
    · unfold multiplier
      rw [mul_assoc,norm_mul]
      exact mul_le_mul (hr V hv) (hm' V hv) (norm_nonneg _) (abs_nonneg _)
    · have hz : β V = 0 := by_contra fun h => hv (hβ (subset_tsupport _ h))
      change ‖β V‖ ≤ _
      rw [hz,norm_zero]
      positivity
  · intro i j
    let f := fun V => ‖cutoffField β i j V‖ ^ 2
    have he : (∫ V in K, f V) = ∫ V, f V := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro V hv
      have hv' : V ∉ tsupport β := fun h => hv (hβ h)
      simp [f,cutoffField,particleGradient_zero_outside hv']
    change (∫ V, f V) ≤ _
    rw [← he]
    refine (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (f := f) (μ := volume)
      hK.measure_lt_top ?_)
    intro V hv
    unfold f cutoffField
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hu i V hv) (hu j V hv))) _

end FengWangKac.Sharp.PowerLocal
