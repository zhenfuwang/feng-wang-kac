import FengWangKac.PairDefectSplit

/-!
# Pointwise mean identities for the two truncated pair interactions

The derivative of the cutoff in the first velocity appears in the
divergence of the truncated mean. The entire divergence in the second
velocity integrates to zero, including its cutoff derivative.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

open PairDefect

variable {f : Velocity → ℝ} {G H K a R : ℝ}

namespace FluxBounds

private theorem small_partner (h : FluxBounds f G H) (hw : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hp : ∀ x, 0 < f x) (hR : 0 < R) (v : Velocity) :
    Integrable (fun w => directed f (smallFlux f R) w v * f w) ∧
    (∫ w, directed f (smallFlux f R) w v * f w) = 0 := by
  refine partner_zero hd hp (fun _ he => h.smallFlux_diff R he.symm) ?_
  obtain ⟨B,_,hb⟩ := fluxCutoff_uniform
  have hh := h.partner_tangent hw hd hp v
  have he : (fun w => f w • smallFlux f R w v) =
      fun w => (fluxCutoff R w * fluxCutoff R v) • (f w • collisionFlux f w v) := by
    funext w
    rw [smallFlux,smul_comm (f w)]
  rw [he]
  refine hh.smul ((fluxCutoff_diff R).mul_const _) ?_ (B := B) ?_
  · intro w
    rw [norm_mul,Real.norm_of_nonneg (fluxCutoff_nonneg R w),
      Real.norm_of_nonneg (fluxCutoff_nonneg R v)]
    exact mul_le_one₀ (fluxCutoff_le_one _ _) (fluxCutoff_nonneg _ _) (fluxCutoff_le_one _ _)
  · intro w
    rw [fderiv_mul_const (fluxCutoff_diff R w),norm_smul,
      Real.norm_of_nonneg (fluxCutoff_nonneg R v)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (fluxCutoff_le_one _ _)).trans (hb R hR w)

private theorem small_directed (h : FluxBounds f G H) (hw : FluxWeight f K a)
    (R : ℝ) (v : Velocity) :
    Integrable (fun w => directed f (smallFlux f R) v w * f w) ∧
    (∫ w, directed f (smallFlux f R) v w * f w) = smallMeanDefect f R v := by
  obtain ⟨hi,hd⟩ := h.weighted_derivative (hw.body R) v
  have hj := h.weighted_integrable (hw.body R) v
  let Y := _root_.gradient (fluxCutoff R) v + fluxCutoff R v • logGradient f v
  let L := innerSL ℝ Y
  have ht := (FisherPair.trace.integrable_comp hi).const_mul (fluxCutoff R v)
  have hs := L.integrable_comp hj
  have he : (fun w => directed f (smallFlux f R) v w * f w) =ᵐ[volume]
      (fun w => fluxCutoff R v * FisherPair.trace
        (bodyWeight f R w • fderiv ℝ (fun x => collisionFlux f x w) v) +
        L (bodyWeight f R w • collisionFlux f v w)) := by
    filter_upwards [ae_velocity_ne v] with w hw'
    rw [directed,smallFlux,show (fun x => smallFlux f R x w) =
      (fun x => (fluxCutoff R x * fluxCutoff R w) • collisionFlux f x w) from rfl,
      velocityDivergence_smul ((fluxCutoff_diff R v).mul_const _) (h.differentiableAt_flux hw'),
      FisherPair.divergence_trace (h.differentiableAt_flux hw'),gradient_mul_const
      (fluxCutoff_diff R v),map_smul,smul_eq_mul]
    simp only [L,Y,innerSL_apply,inner_add_left,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (collisionFlux f v w) (logGradient f v),bodyWeight]
    ring
  refine ⟨(ht.add hs).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add ht hs,integral_const_mul,
    FisherPair.trace.integral_comp_comm hi,L.integral_comp_comm hj,smallMeanDefect,
    smallMeanFlux_eq,velocityDivergence_smul (fluxCutoff_diff R v) hd.differentiableAt,
    FisherPair.divergence_trace hd.differentiableAt,hd.fderiv]
  change _ + ⟪_root_.gradient (fluxCutoff R) v + fluxCutoff R v • logGradient f v,
    weightedFlux f (bodyWeight f R) v⟫_ℝ = _
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_comm (logGradient f v)]
  ring

/-- The small-velocity pair average at any fixed velocity. -/
theorem smallPairDefect_mean (h : FluxBounds f G H) (hw : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hp : ∀ x, 0 < f x) (hR : 0 < R) (v : Velocity) :
    Integrable (fun w => smallPairDefect f R v w * f w) ∧
    (∫ w, smallPairDefect f R v w * f w) = smallMeanDefect f R v := by
  obtain ⟨hi,he⟩ := h.small_directed hw R v
  obtain ⟨hj,hz⟩ := h.small_partner hw hd hp hR v
  simp only [smallPairDefect,add_mul]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,he,hz,add_zero]

/-- The large-velocity pair average follows by subtraction. -/
theorem largePairDefect_mean (h : FluxBounds f G H) (hw : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hp : ∀ x, 0 < f x) (hR : 0 < R) (v : Velocity) :
    Integrable (fun w => largePairDefect f R v w * f w) ∧
    (∫ w, largePairDefect f R v w * f w) = largeMeanDefect f R v := by
  obtain ⟨hi,he⟩ := h.pairDefect_mean hw hd hp v
  obtain ⟨hj,hs⟩ := h.smallPairDefect_mean hw hd hp hR v
  have hsub : (fun w => largePairDefect f R v w * f w) =ᵐ[volume]
      fun w => pairDefect f v w * f w - smallPairDefect f R v w * f w := by
    filter_upwards [ae_velocity_ne v] with w hne
    rw [h.pairDefect_split R hne,add_mul,add_sub_cancel_left]
  refine ⟨(hi.sub hj).congr hsub.symm,?_⟩
  rw [integral_congr_ae hsub,integral_sub hi hj,he,hs,h.meanDefect_split hw R,add_sub_cancel_left]

end FluxBounds
end FengWangKac
