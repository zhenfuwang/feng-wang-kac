import FengWangKac.KacBump

/-!
# The divergence of a mollified particle field

The two spatial arguments of the translated kernel have opposite gradients.
Consequently the divergence of the mollified field at a point is the
negative pairing of the field with the particle gradient of the translated
kernel. We also record classical integration by parts against a compact test.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace Convolution

namespace FengWangKac

variable {N : ℕ} {g φ : Configuration N → ℝ} {B : Configuration N → Velocity}

private theorem bump_gradient_component (n : ℕ) (i : Fin N) (k : Fin 3)
    (V W : Configuration N) :
    particleGradient (particleBumpTest n V) i W k =
      -fderiv ℝ (particleBump n) (V - W) (injectionAt i (EuclideanSpace.single k 1)) := by
  have hd := ((particleBump_smooth n).differentiable (by simp) (V - W)).hasFDerivAt.comp W
    ((hasFDerivAt_const V W).sub (hasFDerivAt_id W))
  change particleGradient (particleBump n ∘ (V - ·)) i W k = _
  rw [particleGradient_apply hd.differentiableAt, hd.fderiv]
  simp

private theorem gradient_mollify_component (hi : Integrable g) (n : ℕ) (i : Fin N)
    (k : Fin 3) (V : Configuration N) :
    particleGradient (particleMollify n g) i V k =
      -(∫ W, particleGradient (particleBumpTest n V) i W k * g W) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hc : ContDiff ℝ 1 (particleBump (N := N) n) := (particleBump_smooth n).of_le (by simp)
  have hk := particleBump_compact (N := N) n
  have hd := hk.hasFDerivAt_convolution_right L hi.locallyIntegrable hc V
  change particleGradient (g ⋆[L] particleBump n) i V k = _
  rw [particleGradient_apply hd.differentiableAt, hd.fderiv,
    convolution_precompR_apply L hi.locallyIntegrable (hk.fderiv ℝ) (hc.continuous_fderiv le_rfl)]
  simp_rw [bump_gradient_component, neg_mul, integral_neg, neg_neg]
  rfl

private theorem mollify_component (hi : Integrable B) (n : ℕ) (k : Fin 3) :
    (fun V => particleMollify n B V k) = particleMollify n (fun W => B W k) := by
  funext V
  have he := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) k).integral_comp_comm
    (particleMollify_integrand hi.locallyIntegrable n V)
  exact he.symm

/-- No differentiability of the field before convolution is needed. -/
theorem particleDivergence_mollify (hi : Integrable B) (n : ℕ) (i : Fin N)
    (V : Configuration N) :
    particleDivergence (particleMollify n B) i V =
      -(∫ W, ⟪particleGradient (particleBumpTest n V) i W, B W⟫_ℝ) := by
  have hB (k : Fin 3) : Integrable (fun W => B W k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hi
  have hg := particleBumpTest_smooth n V
  have hc := (contDiff_particleGradient hg i).continuous
  have hk := compact_particleGradient (hg.differentiable (by simp)) (particleBumpTest_compact n V) i
  have hi' (k : Fin 3) :
      Integrable (fun W => particleGradient (particleBumpTest n V) i W k * B W k) := by
    let P := EuclideanSpace.proj (𝕜 := ℝ) k
    have hp := P.continuous.comp hc
    exact (hB k).bdd_mul hp.aestronglyMeasurable
      ((hk.comp_left (g := P) (map_zero _)).exists_bound_of_continuous hp)
  have he (W : Configuration N) : ⟪particleGradient (particleBumpTest n V) i W, B W⟫_ℝ =
      ∑ k : Fin 3, particleGradient (particleBumpTest n V) i W k * B W k := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  simp_rw [particleDivergence, mollify_component hi,
    fun k => gradient_mollify_component (hB k) n i k V, he]
  rw [Finset.sum_neg_distrib, integral_finset_sum _ (fun k _ => hi' k)]

namespace KacMollifiedFlux

/-- Integration by parts when only the scalar factor has compact support. -/
theorem divergence_ibp (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hb : ContDiff ℝ ∞ B) (i : Fin N) :
    Integrable (fun V => φ V * particleDivergence B i V) ∧
    Integrable (fun V => ⟪particleGradient φ i V, B V⟫_ℝ) ∧
    (∫ V, φ V * particleDivergence B i V) = -(∫ V, ⟪particleGradient φ i V, B V⟫_ℝ) := by
  have hi : Integrable (fun V => φ V * particleDivergence B i V) :=
    (hφ.continuous.mul (contDiff_particleDivergence hb i).continuous).integrable_of_hasCompactSupport
      hk.mul_right
  have hg := compact_particleGradient (hφ.differentiable (by simp)) hk i
  have hs : HasCompactSupport (fun V => ⟪particleGradient φ i V, B V⟫_ℝ) := by
    refine HasCompactSupport.of_support_subset_isCompact hg.isCompact ?_
    intro V hV
    exact subset_tsupport _ (show particleGradient φ i V ≠ 0 from fun hv => hV (by simp [hv]))
  have hj : Integrable (fun V => ⟪particleGradient φ i V, B V⟫_ℝ) :=
    ((contDiff_particleGradient hφ i).continuous.inner hb.continuous).integrable_of_hasCompactSupport
      hs
  refine ⟨hi,hj,eq_neg_iff_add_eq_zero.mpr ?_⟩
  rw [← integral_add hi hj]
  refine Eq.trans (integral_congr_ae ?_)
    (integral_particleDivergence (hφ.smul hb) hk.smul_right i)
  filter_upwards with V
  exact (particleDivergence_smul (hφ.differentiable (by simp) V)
    (hb.differentiable (by simp) V) i).symm

end KacMollifiedFlux
end FengWangKac
