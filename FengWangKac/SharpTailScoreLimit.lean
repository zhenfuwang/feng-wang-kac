import FengWangKac.SharpTailBasic
import FengWangKac.MollifiedScore
import FengWangKac.ParticleMollifierBound
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Passing the power chain rule through particle mollification

We use a moving L¹ majorant obtained by mollifying the norm of the
weighted score. No assumption on pointwise derivatives of the particle
law is used.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped InnerProductSpace Topology

namespace FengWangKac.Sharp

variable {N : ℕ} {P : Configuration N → ℝ} {l L p : ℝ}

theorem PowerEnvelope.mollify_bounds (hP : PowerEnvelope l L P) (hl : 0 < l) (hL : 0 < L)
    (n : ℕ) (V : Configuration N) :
    0 < particleMollify n P V ∧ particleMollify n P V ≤ exp (L * N) := by
  have hb : ∀ᵐ W ∂volume, 1 * exp (-L * energy W) ≤ P W ∧
      P W ≤ exp (L * N) * exp (-l * energy W) := by
    simpa only [sub_eq_add_neg,← neg_mul,exp_add,one_mul] using hP.bounds
  obtain ⟨h₀,h₁⟩ := particleMollify_gaussian (exp_pos _) hl hL zero_lt_one hP.integrable hb n V
  have he := (Nat.cast_nonneg _).trans (energy_ge_count V)
  exact ⟨lt_of_lt_of_le (by positivity) h₀,h₁.trans (mul_le_of_le_one_right (exp_pos _).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) he)))⟩

theorem particleGradient_rpow {V : Configuration N} (hd : DifferentiableAt ℝ P V)
    (ht : P V ≠ 0) (i : Fin N) (p : ℝ) :
    particleGradient (fun W => P W ^ p) i V = (p * P V ^ (p - 1)) • particleGradient P i V := by
  have hg := hd.hasFDerivAt.rpow_const (p := p) (Or.inl ht)
  rw [particleGradient_eq hg.differentiableAt,particleGradient_eq hd,hg.fderiv,
    ContinuousLinearMap.smul_comp,map_smulₛₗ]
  rfl

theorem support_bound {E : Type*} [NormedAddCommGroup E] {X : Configuration N → E}
    (hc : Continuous X) (hk : HasCompactSupport X) :
    ∃ M > (0:ℝ), ∀ V, ‖X V‖ ≤ M := by
  obtain ⟨M,hM⟩ := hk.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun V => ?_⟩
  by_cases hx : X V = 0
  · rw [hx,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  exact (hM V (subset_tsupport X hx)).trans (le_max_right _ _)

theorem PowerEnvelope.mollified_pair_limit (hP : PowerEnvelope l L P) (hl : 0 < l)
    (hL : 0 < L) (hp : 1 ≤ p) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g X : Configuration N → E} (hg : Integrable g) (hc : Continuous X)
    (hk : HasCompactSupport X) :
    ∃ C : ℝ, ParticleIntegralLimit
      (fun n V => particleMollify n P V ^ (p-1) * ⟪particleMollify n g V,X V⟫_ℝ)
      (fun V => P V ^ (p-1) * ⟪g V,X V⟫_ℝ) C := by
  obtain ⟨M,hM,hm⟩ := support_bound hc hk
  let D := exp (L * N) ^ (p-1) * M
  let z := fun V => D * ‖g V‖
  let Z := fun n V => D * particleMollify n (fun W => ‖g W‖) V
  have hp' := sub_nonneg.mpr hp
  refine ⟨∫ V, z V,ParticleIntegralLimit.of_majorant (Z := Z) (z := z) ?_ ?_
    (fun n => (particleMollify_integrable hg.norm n).const_mul D) (hg.norm.const_mul D)
    ?_ ?_ ?_ rfl⟩
  · intro n
    exact (((particleMollify_smooth hP.integrable.locallyIntegrable n).continuous.rpow_const
      (fun _ => Or.inr hp')).mul
      ((particleMollify_smooth hg.locallyIntegrable n).continuous.inner hc)).aestronglyMeasurable
  · filter_upwards [particleMollify_ae_tendsto hP.integrable.locallyIntegrable,
      particleMollify_ae_tendsto hg.locallyIntegrable] with V hv hw
    exact (hv.rpow_const (Or.inr hp')).mul (hw.inner tendsto_const_nhds)
  · filter_upwards [particleMollify_ae_tendsto hg.norm.locallyIntegrable] with V hv
    exact hv.const_mul D
  · intro n
    filter_upwards with V
    obtain ⟨hv,hu⟩ := hP.mollify_bounds hl hL n V
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hv _)]
    have hg' := particleMollify_norm_le n g V
    have hX := (abs_real_inner_le_norm (particleMollify n g V) (X V)).trans
      (mul_le_mul hg' (hm V) (norm_nonneg _) ((norm_nonneg _).trans hg'))
    exact (mul_le_mul (Real.rpow_le_rpow hv.le hu hp') hX (abs_nonneg _)
      (by positivity)).trans_eq (by unfold Z D; ring)
  · intro n
    unfold Z z
    rw [integral_const_mul,integral_const_mul,particleMollify_integral hg.norm]

end FengWangKac.Sharp
