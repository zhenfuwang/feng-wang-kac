import FengWangKac.ScoreReference
import Mathlib.Analysis.Convolution

/-!
# Particle gradients of convolutions

A compactly supported smooth kernel can be differentiated under the
integral. The weak particle score then moves the derivative to the
density. These identities hold at every spatial point and do not require
that the density have a classical representative.
-/

noncomputable section
open MeasureTheory InnerProductSpace
open scoped ContDiff InnerProductSpace Convolution

namespace FengWangKac

variable {N : ℕ} {F ρ : Configuration N → ℝ} {A : Configuration N → Configuration N}

private theorem divergence_translated_kernel (hρ : ContDiff ℝ 1 ρ) (V W : Configuration N)
    (i : Fin N) (p : Velocity) :
    particleDivergence (fun Y => ρ (V - Y) • p) i W =
      -(fderiv ℝ ρ (V - W) (injectionAt i p)) := by
  have hd := ((hρ.differentiable le_rfl) (V - W)).hasFDerivAt.comp W
    ((hasFDerivAt_const V W).sub (hasFDerivAt_id W))
  have hc : particleDivergence (fun _ : Configuration N => p) i W = 0 := by
    simp [particleDivergence, particleGradient, gradient]
  change particleDivergence (fun Y => (ρ ∘ (V - ·)) Y • p) i W = _
  rw [particleDivergence_smul hd.differentiableAt (differentiableAt_const p) i, hc,
    mul_zero, zero_add, particleGradient_eq hd.differentiableAt, toDual_symm_apply,
    ContinuousLinearMap.comp_apply, hd.fderiv]
  simp

/-- The gradient of the convolution is the convolution of the density
times its score, with the same kernel. No positivity or normalization of
the kernel is required. -/
theorem HasWeakScore.gradient_convolution (ha : HasWeakScore F A)
    (hi : LocallyIntegrable F volume) (hρ : ContDiff ℝ 1 ρ) (hk : HasCompactSupport ρ)
    (i : Fin N) (V : Configuration N) :
    particleGradient (fun X => ∫ W, ρ (X - W) • F W) i V =
      ∫ W, ρ (V - W) • (F W • A W i) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hd := hk.hasFDerivAt_convolution_right L hi hρ V
  have hu : ContDiff ℝ 1 (fun W => ρ (V - W)) :=
    hρ.comp (contDiff_const.sub contDiff_id)
  have hs : HasCompactSupport (fun W => ρ (V - W)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hk.isCompact.image (show Continuous (fun W => V - W) by fun_prop)) ?_
    intro W hW
    exact ⟨V - W, subset_tsupport ρ hW, sub_sub_cancel V W⟩
  have hg := (ha.integrable i).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    hu.continuous hs
  apply ext_inner_left ℝ
  intro p
  have hx : HasCompactSupport (fun W => ρ (V - W) • p) :=
    hs.comp_left (g := fun a => a • p) (zero_smul _ _)
  have hw := ha.weak i _ (hu.smul (contDiff_const (c := p))) hx
  simp_rw [divergence_translated_kernel hρ, neg_mul] at hw
  rw [integral_neg, neg_inj] at hw
  have he : ⟪p, ∫ W, ρ (V - W) • (F W • A W i)⟫_ℝ =
      ∫ W, ⟪p, ρ (V - W) • (F W • A W i)⟫_ℝ :=
    ((innerSL ℝ p).integral_comp_comm hg).symm
  change ⟪p,particleGradient (F ⋆[L] ρ) i V⟫_ℝ = _
  rw [he, real_inner_comm _ p, particleGradient_eq hd.differentiableAt,
    toDual_symm_apply, ContinuousLinearMap.comp_apply, hd.fderiv,
    convolution_precompR_apply L hi (hk.fderiv ℝ) (hρ.continuous_fderiv le_rfl)]
  change (∫ W, fderiv ℝ ρ (V - W) (injectionAt i p) * F W) = _
  rw [hw]
  apply integral_congr_ae
  filter_upwards with W
  rw [real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm p]
  ring

end FengWangKac
