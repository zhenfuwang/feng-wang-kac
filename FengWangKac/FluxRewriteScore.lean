import FengWangKac.Defect
import FengWangKac.PairRadial

/-!
# Weak logarithmic scores and localization of the test field

The weak score represents the distributional derivative of the particle
density after subtracting the score of the tensor reference. Its values
at zeros of the particle density play no role. A compact energy support
allows testing the weak identity with arbitrary C¹ fields.
-/

noncomputable section
open MeasureTheory Real Filter Metric Finset
open scoped InnerProductSpace Topology

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ}
  {P : Configuration N → Configuration N} {K : ℝ}

/-- Distributional meaning of a relative score. We use compactly supported
C¹ vector tests in a single particle variable at a time. -/
structure HasWeakRelativeScore (F : Configuration N → ℝ) (f : Velocity → ℝ)
    (P : Configuration N → Configuration N) : Prop where
  integrable : ∀ i, Integrable (fun V => F V • P V i)
  weak : ∀ (i : Fin N) (X : Configuration N → Velocity),
    ContDiff ℝ 1 X → HasCompactSupport X →
    (∫ V, (particleDivergence X i V + ⟪X V, logGradient f (V i)⟫_ℝ) * F V) =
      -(∫ V, ⟪P V i, X V⟫_ℝ * F V)

theorem lowEnergy_isCompact (K : ℝ) (N : ℕ) : IsCompact (lowEnergy K N) := by
  refine (isCompact_closedBall (0 : Configuration N) (√(K * N))).of_isClosed_subset
    (isClosed_le contDiff_energy.continuous continuous_const) ?_
  intro V hV
  have he : ‖V‖ ^ 2 ≤ K * N := (norm_sq_le_energy V).trans hV
  rw [mem_closedBall, dist_zero_right]
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans he)).mpr he

theorem integrable_mul_lowEnergy (hF : Integrable F) (hs : Function.support F ⊆ lowEnergy K N)
    {g : Configuration N → ℝ} (hg : Continuous g) : Integrable (fun V => g V * F V) := by
  obtain ⟨C,hC⟩ := (lowEnergy_isCompact K N).exists_bound_of_continuousOn hg.continuousOn
  refine (hF.norm.const_mul C).mono'
    (hg.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
  filter_upwards with V
  by_cases h : F V = 0
  · simp [h]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC V (hs h)) (norm_nonneg _)

theorem continuous_particleDivergence {X : Configuration N → Velocity}
    (hX : ContDiff ℝ 1 X) (i : Fin N) : Continuous (particleDivergence X i) := by
  apply continuous_finset_sum; intro k _
  have hk : ContDiff ℝ 1 (fun W => X W k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hX
  simp_rw [fun V => particleGradient_apply (hk.differentiable le_rfl V) i k]
  exact (hk.continuous_fderiv le_rfl).clm_apply continuous_const

namespace HasWeakRelativeScore

theorem integrable_pairing (hp : HasWeakRelativeScore F f P)
    (hs : Function.support F ⊆ lowEnergy K N) (i : Fin N)
    {X : Configuration N → Velocity} (hX : AEStronglyMeasurable X volume)
    {C : ℝ} (hb : ∀ V ∈ lowEnergy K N, ‖X V‖ ≤ C) :
    Integrable (fun V => ⟪P V i, X V⟫_ℝ * F V) := by
  have he : (fun V => ⟪P V i, X V⟫_ℝ * F V) = fun V => ⟪F V • P V i, X V⟫_ℝ :=
    funext fun V => by rw [real_inner_smul_left, mul_comm]
  rw [he]
  have hi : Continuous (fun p : Velocity × Velocity => ⟪p.1, p.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  refine ((hp.integrable i).norm.mul_const C).mono'
    (hi.comp_aestronglyMeasurable ((hp.integrable i).aestronglyMeasurable.prodMk hX)) ?_
  filter_upwards with V
  by_cases h : F V = 0
  · simp [h]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hb V (hs h)) (norm_nonneg _))

private theorem energy_test (K : ℝ) (N : ℕ) :
    ∃ χ : Configuration N → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
      ∀ V ∈ lowEnergy K N, χ =ᶠ[𝓝 V] fun _ => 1 := by
  let g := fun V : Configuration N => K * N + 2 - energy V
  have hg : ContDiff ℝ 1 g := contDiff_const.sub (contDiff_energy.of_le (by simp))
  refine ⟨smoothTransition ∘ g, smoothTransition.contDiff.comp hg,
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (√(K * N + 2))) ?_, ?_⟩
  · intro V hV
    have he : energy V ≤ K * N + 2 :=
      le_of_not_gt fun h => hV (smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le))
    rw [mem_closedBall, dist_zero_right]
    have hn := (norm_sq_le_energy V).trans he
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hn)).mpr hn
  · intro V hV
    have h : 1 < g V := by
      change energy V ≤ K * N at hV
      unfold g
      linarith
    filter_upwards [hg.continuous.continuousAt.eventually (Ioi_mem_nhds h)] with W hW
    exact smoothTransition.one_of_one_le hW.le

/-- No behavior of the test at infinity is required on an energy branch. -/
theorem test (hp : HasWeakRelativeScore F f P) (hs : Function.support F ⊆ lowEnergy K N)
    (i : Fin N) {X : Configuration N → Velocity} (hX : ContDiff ℝ 1 X) :
    (∫ V, (particleDivergence X i V + ⟪X V, logGradient f (V i)⟫_ℝ) * F V) =
      -(∫ V, ⟪P V i, X V⟫_ℝ * F V) := by
  obtain ⟨χ,hχ,hk,h1⟩ := energy_test K N
  let Y := fun V => χ V • X V
  have he (V) (hV : F V ≠ 0) : Y V = X V := by
    rw [show Y V = χ V • X V from rfl, (h1 V (hs hV)).eq_of_nhds, one_smul]
  refine Eq.trans (integral_congr_ae ?_) ((hp.weak i Y (hχ.smul hX) hk.smul_right).trans
    (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards with V
    by_cases hV : F V = 0
    · simp [hV]
    have hgrad : particleGradient χ i V = 0 := by
      rw [particleGradient_eq (hχ.differentiable le_rfl V),
        (h1 V (hs hV)).fderiv_eq, fderiv_const_apply]
      simp
    rw [he V hV]
    unfold Y
    rw [particleDivergence_smul (hχ.differentiable le_rfl V) (hX.differentiable le_rfl V),
      hgrad, inner_zero_left, add_zero, (h1 V (hs hV)).eq_of_nhds, one_mul]
  · filter_upwards with V
    by_cases hV : F V = 0
    · simp [hV]
    rw [he V hV]

theorem mean (hp : HasWeakRelativeScore F f P) (hF : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) (hg : Continuous (logGradient f))
    (hJ : ContDiff ℝ 1 (meanFlux f)) (i : Fin N) :
    Integrable (fun V => meanDefect f (V i) * F V) ∧
    Integrable (fun V => ⟪P V i, meanFlux f (V i)⟫_ℝ * F V) ∧
    (∫ V, meanDefect f (V i) * F V) = -(∫ V, ⟪P V i, meanFlux f (V i)⟫_ℝ * F V) := by
  let X := fun V : Configuration N => meanFlux f (V i)
  have hX : ContDiff ℝ 1 X := hJ.comp (contDiff_apply ℝ Velocity i)
  have he (V : Configuration N) : meanDefect f (V i) =
      particleDivergence X i V + ⟪X V, logGradient f (V i)⟫_ℝ := by
    simp only [meanDefect, velocityDivergence, particleDivergence, particleGradient, X,
      Function.update_self]
  simp_rw [he]
  obtain ⟨C,hC⟩ := (lowEnergy_isCompact K N).exists_bound_of_continuousOn hX.continuous.continuousOn
  exact ⟨integrable_mul_lowEnergy hF hs ((continuous_particleDivergence hX i).add
    (hX.continuous.inner (hg.comp (continuous_apply i)))),
    hp.integrable_pairing hs i hX.continuous.aestronglyMeasurable hC, hp.test hs i hX⟩

end HasWeakRelativeScore
end FengWangKac
