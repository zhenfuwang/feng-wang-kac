import FengWangKac.FluxRewriteScore

/-!
# Inverse separation under a density with a weak score

The regularized unit radial vector has norm at most one and particle
divergence at least the regularized inverse separation. Testing the weak
identity against this field, and using Fatou's lemma, gives integrability
of the singularity in Lemma 4.4 against the particle law.
-/

noncomputable section
open MeasureTheory Real Filter Finset InnerProductSpace
open scoped InnerProductSpace Topology

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ}
  {P : Configuration N → Configuration N} {K ε : ℝ} {i j : Fin N}

private def inverseRadius (ε r : ℝ) := (√(r + ε))⁻¹

private def radialTest (ε : ℝ) (i j : Fin N) (V : Configuration N) :=
  inverseRadius ε (separationSq i j V) • (V i - V j)

private theorem inverseRadius_contDiff (he : 0 < ε) (i j : Fin N) :
    ContDiff ℝ 1 (inverseRadius ε ∘ separationSq i j) := by
  have h (V : Configuration N) : 0 < separationSq i j V + ε := by
    unfold separationSq; positivity
  exact ((((contDiff_separationSq i j).of_le (by simp)).add contDiff_const).sqrt
    (fun V => (h V).ne')).inv (fun V => (sqrt_pos.mpr (h V)).ne')

private theorem radialTest_contDiff (he : 0 < ε) (i j : Fin N) :
    ContDiff ℝ 1 (radialTest ε i j) :=
  (inverseRadius_contDiff he i j).smul ((contDiff_apply ℝ Velocity i).sub
    (contDiff_apply ℝ Velocity j))

private theorem radialTest_le (he : 0 < ε) (i j : Fin N) (V : Configuration N) :
    ‖radialTest ε i j V‖ ≤ 1 := by
  rw [radialTest, norm_smul, inverseRadius, separationSq, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity), mul_one]
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)

private theorem divergence_separation (hij : i ≠ j) (V : Configuration N) :
    particleDivergence (fun W => W i - W j) i V = 3 := by
  have hd (k : Fin 3) : gradient (fun v : Velocity => v k - V j k) (V i) k = 1 := by
    have hh : HasFDerivAt (fun v : Velocity => v k - V j k)
        (EuclideanSpace.proj (𝕜 := ℝ) k) (V i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.sub_const _
    have he := EuclideanSpace.inner_single_right k (1 : ℝ)
      (gradient (fun v : Velocity => v k - V j k) (V i))
    rw [gradient, hh.fderiv, toDual_symm_apply] at he
    simpa [gradient, hh.fderiv] using he.symm
  simp [particleDivergence, particleGradient, Function.update_of_ne hij.symm, hd]

private theorem radialTest_lower (he : 0 < ε) (hij : i ≠ j) (V : Configuration N) :
    inverseRadius ε (separationSq i j V) ≤ particleDivergence (radialTest ε i j) i V := by
  let r := separationSq i j V
  have hr : 0 ≤ r := sq_nonneg _
  have hs : 0 < r + ε := by positivity
  have hs' := Real.sqrt_pos.mpr hs
  have hd : HasDerivAt (inverseRadius ε) (-(1 / (2 * √(r + ε))) / √(r + ε) ^ 2) r :=
    (((hasDerivAt_id' r).add_const ε).sqrt hs.ne').inv hs'.ne'
  change inverseRadius ε r ≤ particleDivergence
    (fun W => (inverseRadius ε ∘ separationSq i j) W • (W i - W j)) i V
  rw [particleDivergence_smul ((inverseRadius_contDiff he i j).differentiable le_rfl V)
    (by fun_prop), divergence_separation hij, particleGradient_separation hij hd.differentiableAt,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  change inverseRadius ε r ≤ inverseRadius ε r * 3 + 2 * deriv (inverseRadius ε) r * r
  rw [hd.deriv, inverseRadius]
  field_simp
  nlinarith [Real.sq_sqrt hs.le]

private theorem integrable_of_uniform_integral {g : ℕ → Configuration N → ℝ}
    (hg : ∀ n, Integrable (g n)) (hn : ∀ n, 0 ≤ᵐ[volume] g n)
    {C : ℝ} (hb : ∀ n, (∫ V, g n V) ≤ C) (hm : AEStronglyMeasurable F volume)
    (hp : 0 ≤ᵐ[volume] F) (ht : ∀ᵐ V ∂volume, Tendsto (fun n => g n V) atTop (𝓝 (F V))) :
    Integrable F := by
  refine ⟨hm, (hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
  have hlim := lintegral_liminf_le' (fun n => (hg n).aemeasurable.ennreal_ofReal)
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
  refine le_trans (le_trans (lintegral_congr_ae ?_).le hlim) ?_
  · filter_upwards [ht] with V hV
    exact (ENNReal.tendsto_ofReal hV).liminf_eq.symm
  · refine liminf_le_of_frequently_le ?_
    refine Eventually.frequently (Eventually.of_forall ?_)
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hg n) (hn n)]
    exact ENNReal.ofReal_le_ofReal (hb n)

/-- A first order Hardy estimate for one pair, obtained from the weak
score. There is no assumed control of the density on the diagonal. -/
theorem HasWeakRelativeScore.inverse_separation (hp : HasWeakRelativeScore F f P)
    (hF : Integrable F) (hn : 0 ≤ᵐ[volume] F) (hs : Function.support F ⊆ lowEnergy K N)
    (hg : Continuous (logGradient f)) (hij : i ≠ j) :
    Integrable (fun V => ‖V i - V j‖⁻¹ * F V) := by
  let e := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let g (n : ℕ) (V : Configuration N) := inverseRadius (e n) (separationSq i j V) * F V
  let L := fun V : Configuration N => ‖logGradient f (V i)‖ * F V
  let R := fun V : Configuration N => ‖F V • P V i‖
  have hR : Integrable R := (hp.integrable i).norm
  have hc : Continuous (fun V : Configuration N => logGradient f (V i)) :=
    hg.comp (continuous_apply i)
  have hL : Integrable L := integrable_mul_lowEnergy hF hs hc.norm
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have hi (n : ℕ) : Integrable (g n) :=
    integrable_mul_lowEnergy hF hs (inverseRadius_contDiff (he n) i j).continuous
  have hn' (n : ℕ) : 0 ≤ᵐ[volume] g n := by
    filter_upwards [hn] with V hv
    exact mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) hv
  refine integrable_of_uniform_integral hi hn' (C := (∫ V, R V) + ∫ V, L V) ?_ ?_ ?_ ?_
  · intro n
    let X := radialTest (e n) i j
    have hX := radialTest_contDiff (he n) i j
    let D := fun V => (particleDivergence X i V + ⟪X V, logGradient f (V i)⟫_ℝ) * F V
    have hD : Integrable D := integrable_mul_lowEnergy hF hs
      ((continuous_particleDivergence hX i).add (hX.continuous.inner hc))
    have hB : Integrable (fun V => ⟪P V i, X V⟫_ℝ * F V) :=
      hp.integrable_pairing hs i hX.continuous.aestronglyMeasurable
        (fun V _ => radialTest_le (he n) i j V)
    have hb : (∫ V, D V) ≤ ∫ V, R V := by
      unfold D
      rw [hp.test hs i hX, ← integral_neg]
      refine integral_mono hB.neg hR ?_
      intro V
      change -(⟪P V i, X V⟫_ℝ * F V) ≤ ‖F V • P V i‖
      rw [mul_comm, ← real_inner_smul_left]
      exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (radialTest_le (he n) i j V)))
    refine le_trans (integral_mono_ae (hi n) (hD.add hL) ?_) ?_
    · filter_upwards [hn] with V hv
      change inverseRadius (e n) (separationSq i j V) * F V ≤ D V + L V
      unfold D L
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hv
      have hlow := radialTest_lower (he n) hij V
      have hinner : -⟪X V, logGradient f (V i)⟫_ℝ ≤ ‖logGradient f (V i)‖ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (radialTest_le (he n) i j V)))
      exact hlow.trans (by change particleDivergence X i V ≤ _; linarith)
    · simp only [Pi.add_apply, integral_add hD hL]
      exact add_le_add hb le_rfl
  · have hd : Continuous (fun V : Configuration N => V i - V j) := by fun_prop
    exact hd.norm.measurable.inv.aestronglyMeasurable.mul hF.aestronglyMeasurable
  · filter_upwards [hn] with V hv
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hv
  · filter_upwards [ae_velocities_ne hij] with V hV
    have ht : Tendsto (fun n => separationSq i j V + e n) atTop (𝓝 (separationSq i j V)) :=
      by simpa [e] using (tendsto_const_nhds (x := separationSq i j V)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hr : 0 < separationSq i j V := pow_pos (norm_sub_pos_iff.mpr hV) _
    have hu := (ht.sqrt.inv₀ (sqrt_pos.mpr hr).ne').mul_const (F V)
    simpa only [g, inverseRadius, separationSq, Real.sqrt_sq (norm_nonneg _)] using hu

end FengWangKac
