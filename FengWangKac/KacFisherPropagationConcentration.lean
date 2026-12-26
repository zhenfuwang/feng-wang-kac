import FengWangKac.KacFisherPropagationPeak

/-!
# Uniform approximation on compact sets

The normalized polynomial moments reproduce compactly supported
continuous functions uniformly on any region where all relevant
translation vectors lie in the normalizing ball. This works for both
function values and Fréchet derivatives.
-/

noncomputable section
open MeasureTheory Real Metric Set Filter
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation.Peak

variable {N : ℕ} {R : ℝ} {Q : Configuration N → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : Configuration N → E} {D : Set (Configuration N)}

theorem approximation (h : Peak R Q) (hf : Continuous F) (hk : HasCompactSupport F)
    (hD : ∀ V ∈ D, ∀ U ∈ tsupport F, ‖V-U‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ V ∈ D, ‖smoothBy (kernel R Q n) F V - F V‖ ≤ ε := by
  let S := closedBall (0 : Configuration N) R
  have hS : IsCompact S := isCompact_closedBall _ _
  have hm : 0 < volume.real S :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ h.radius).ne' measure_closedBall_lt_top.ne
  let b := ε / 2 / volume.real S
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (hk.uniformContinuous_of_continuous hf) (ε/2) (half_pos hε)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hf
  let M := 2 * |C| + 1
  have hM : 0 < M := by unfold M; positivity
  filter_upwards [h.kernel_small hδ (div_pos hb hM)] with n hn V hV
  let K := kernel R Q n
  have hK : Continuous K := h.kernel_continuous n
  have ht : Continuous (fun W => K W • F (V-W)) := hK.smul (hf.comp (continuous_const.sub continuous_id))
  have he : smoothBy K F V = ∫ W in S, K W • F (V-W) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro W hW
    have hz : F (V-W) = 0 := by
      by_contra hn'
      have hr := hD V hV (V-W) (subset_tsupport F hn')
      rw [sub_sub_cancel] at hr
      exact hW (mem_closedBall.mpr (by simpa using hr))
    rw [hz,smul_zero]
  have he' : F V = ∫ W in S, K W • F V := by
    rw [integral_smul_const]
    exact (congrArg (· • F V) (h.kernel_mass n)).trans (one_smul ℝ _) |>.symm
  have hi := hK.continuousOn.integrableOn_compact (μ := volume) hS
  have hj := (integrableOn_const (μ := volume) (C := b) hS.measure_ne_top)
  rw [he,he',← integral_sub (ht.continuousOn.integrableOn_compact hS)
    ((hK.smul continuous_const).continuousOn.integrableOn_compact hS)]
  refine (norm_integral_le_of_norm_le ((hi.integrable.mul_const (ε / 2)).add hj) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (hS.measurableSet)] with W hW
    change ‖K W • F (V-W) - K W • F V‖ ≤ K W * (ε/2) + b
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (h.kernel_nonneg n W)]
    by_cases hw : ‖W‖ < δ
    · have hv : dist (V-W) V < δ := by simpa [dist_eq_norm] using hw
      have hu := (hd hv).le
      rw [dist_eq_norm] at hu
      exact (mul_le_mul_of_nonneg_left hu (h.kernel_nonneg _ _)).trans
        (le_add_of_nonneg_right hb.le)
    · have hm' : ‖F (V-W) - F V‖ ≤ M := by
        refine (norm_sub_le _ _).trans ((add_le_add (hC _) (hC _)).trans ?_)
        unfold M
        linarith [le_abs_self C]
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (h.kernel_nonneg _ _) (half_pos hε).le))
      exact (mul_le_mul_of_nonneg_left hm' (h.kernel_nonneg _ _)).trans
        ((le_div_iff₀ hM).mp (hn W hW (le_of_not_gt hw)))
  · simp only [Pi.add_apply]
    rw [integral_add (hi.integrable.mul_const _) hj,integral_mul_const,setIntegral_const,smul_eq_mul]
    change (∫ W in closedBall (0 : Configuration N) R, kernel R Q n W) * (ε / 2) +
      volume.real S * b = ε
    rw [h.kernel_mass,one_mul]
    unfold b
    field_simp
    ring

end FengWangKac.KacFisherPropagation.Peak
