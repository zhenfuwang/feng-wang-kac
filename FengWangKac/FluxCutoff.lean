import FengWangKac.FluxTruncation

/-!
# Uniform derivative bounds for the cutoff

The rescaled cutoff has a uniformly bounded derivative even as the scale
shrinks to zero, since the bracket has minimum one. We also record the
divergence estimate by the operator norm in three dimensions.
-/

noncomputable section

open Real Set Filter
open scoped InnerProductSpace ContDiff

namespace FengWangKac

theorem fluxCutoff_diff (R : ℝ) : Differentiable ℝ (fluxCutoff R) :=
  (fluxCutoff_smooth R).differentiable (by simp)

theorem fluxCutoff_derivative_zero {v : Velocity} {R : ℝ} (hv : bracket v ≤ R) :
    fderiv ℝ (fluxCutoff R) v = 0 := by
  apply IsLocalMax.fderiv_eq_zero
  exact Eventually.of_forall fun w => (fluxCutoff_le_one R w).trans_eq (fluxCutoff_one hv).symm

private theorem transition_lipschitz : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : ℝ,
    ‖smoothTransition y - smoothTransition x‖ ≤ B * ‖y - x‖ := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (hs.continuous_deriv (by simp)).continuousOn
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨B, hB₀, fun x y => (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hs.differentiable (by simp) t) ?_ (mem_univ x) (mem_univ y)⟩
  intro t _
  rcases le_total t 0 with ht | ht
  · have hm : IsLocalMin smoothTransition t :=
      Eventually.of_forall fun x => (smoothTransition.zero_of_nonpos ht).trans_le
        (smoothTransition.nonneg x)
    simpa [hm.deriv_eq_zero] using hB₀
  rcases le_total 1 t with ht' | ht'
  · have hm : IsLocalMax smoothTransition t :=
      Eventually.of_forall fun x => (smoothTransition.le_one x).trans_eq
        (smoothTransition.one_of_one_le ht').symm
    simpa [hm.deriv_eq_zero] using hB₀
  exact hB t ⟨ht, ht'⟩

theorem fluxCutoff_uniform : ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 < R → ∀ v : Velocity,
    ‖fderiv ℝ (fluxCutoff R) v‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := transition_lipschitz
  refine ⟨B * 2, by positivity, fun R hR v => norm_fderiv_le_of_lip' ℝ (by positivity)
    (Eventually.of_forall fun w => ?_)⟩
  rcases le_total (2 * R) 1 with hr | hr
  · rw [fluxCutoff_zero hR (hr.trans (bracket_ge_one w)),
      fluxCutoff_zero hR (hr.trans (bracket_ge_one v)), sub_self, norm_zero]
    positivity
  refine (hb _ _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [sub_sub_sub_cancel_left, ← sub_div, norm_div, Real.norm_of_nonneg hR.le,
    Real.norm_eq_abs, div_le_iff₀ hR]
  have h := mul_le_mul_of_nonneg_left hr (norm_nonneg (w-v))
  have h' := bracket_le_dist_add v w
  rw [norm_sub_rev] at h'
  exact abs_le.mpr ⟨by linarith [bracket_le_dist_add w v], by linarith⟩

theorem velocityDivergence_le {X : Velocity → Velocity} {v : Velocity}
    (hd : DifferentiableAt ℝ X v) :
    |velocityDivergence X v| ≤ 3 * ‖fderiv ℝ X v‖ := by
  have h (k : Fin 3) : |gradient (fun w => X w k) v k| ≤ ‖fderiv ℝ X v‖ := by
    rw [← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ k).trans ?_
    let p := EuclideanSpace.proj (𝕜 := ℝ) k
    have he : fderiv ℝ (fun w => X w k) v = p.comp (fderiv ℝ X v) :=
      (p.hasFDerivAt.comp v hd.hasFDerivAt).fderiv
    rw [gradient, LinearIsometryEquiv.norm_map, he]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
      (PiLp.norm_apply_le _ k).trans ((fderiv ℝ X v).le_opNorm x)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => h k)

end FengWangKac
