import FengWangKac.SharpTailScoreLimit
import FengWangKac.InitialParticleFisher
import FengWangKac.KacTestRegularity

/-!
# Weak logarithmic score of a positive real power

Integrating by parts for the smooth powers and then passing to the
limit proves the distributional chain rule. The Gaussian envelope
ensures that the factors with exponent p−1 remain uniformly bounded.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Topology InnerProductSpace

namespace FengWangKac.Sharp

variable {N : ℕ} {P : Configuration N → ℝ} {l L p : ℝ} {A : Configuration N → Configuration N}

theorem PowerEnvelope.rpow_smul_integrable (hP : PowerEnvelope l L P) (hl : 0 < l)
    (hp : 1 ≤ p) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Configuration N → E} (hg : Integrable g) :
    Integrable (fun V => P V ^ (p - 1) • g V) := by
  refine (hg.norm.const_mul (exp (L * N) ^ (p - 1))).mono'
    ((hP.integrable.aemeasurable.pow_const _).aestronglyMeasurable.smul
      hg.aestronglyMeasurable) ?_
  filter_upwards [hP.bounds,hP.pos] with V hv hc
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]
  have he : 0 ≤ energy V := (Nat.cast_nonneg _).trans (energy_ge_count V)
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hc.le (hv.2.trans (exp_le_exp.mpr (sub_le_self _
      (mul_nonneg hl.le he)))) (sub_nonneg.mpr hp)) (norm_nonneg _)

theorem rpow_sub_one_mul {x : ℝ} (hx : 0 < x) (p : ℝ) :
    x ^ (p - 1) * x = x ^ p := by
  rw [Real.rpow_sub_one hx.ne',div_mul_cancel₀ _ hx.ne']

theorem PowerEnvelope.rpow_integrable (hP : PowerEnvelope l L P) (hl : 0 < l)
    (hp : 1 ≤ p) : Integrable (fun V => P V ^ p) := by
  refine (hP.rpow_smul_integrable hl hp hP.integrable).congr ?_
  filter_upwards [hP.pos] with V hv
  exact rpow_sub_one_mul hv p

theorem PowerEnvelope.power_score (hP : PowerEnvelope l L P) (hl : 0 < l) (hL : 0 < L)
    (hp : 1 ≤ p) (ha : HasWeakScore P A) :
    HasWeakScore (fun V => P V ^ p) (p • A) := by
  constructor
  · intro i
    refine ((hP.rpow_smul_integrable hl hp (ha.integrable i)).fun_smul p).congr ?_
    filter_upwards [hP.pos] with V hv
    rw [smul_smul,smul_smul,mul_assoc,rpow_sub_one_mul hv,Pi.smul_apply,Pi.smul_apply,smul_comm,mul_smul]
  intro i X hc hk
  have hdiv := continuous_particleDivergence hc i
  have hdk : HasCompactSupport (particleDivergence X i) :=
    HasCompactSupport.of_support_subset_isCompact hk.isCompact
      (fun _ h => Classical.byContradiction fun hx => h (particleDivergence_zero_outside hx i))
  obtain ⟨_,hd⟩ := hP.mollified_pair_limit hl hL hp hP.integrable hdiv hdk
  obtain ⟨_,hg⟩ := hP.mollified_pair_limit hl hL hp (ha.integrable i) hc.continuous hk
  have hlim := hd.tendsto.add (hg.tendsto.const_mul p)
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hid := tendsto_nhds_unique (hlim.congr (f₂ := fun _ => (0:ℝ)) (by
    intro n
    have hu := particleMollify_smooth hP.integrable.locallyIntegrable n
    have hu' (V) := (hP.mollify_bounds hl hL n V).1
    have hw : ContDiff ℝ 1 (fun V => particleMollify n P V ^ p) :=
      (hu.of_le (by simp)).rpow_const_of_ne fun V => (hu' V).ne'
    rw [← integral_const_mul,← integral_add (hd.integrable n) ((hg.integrable n).const_mul p)]
    refine Eq.trans ?_ (integral_particleDivergence_one (hw.smul hc) hk.smul_left i)
    apply integral_congr_ae
    filter_upwards with V
    rw [particleDivergence_smul (hw.differentiable le_rfl V) (hc.differentiable le_rfl V),
      particleGradient_rpow (hu.differentiable (by simp) V) (hu' V).ne',
      ha.particleGradient_mollify hP.integrable,real_inner_smul_left,RCLike.inner_apply,starRingEnd_apply,star_trivial,
      ← rpow_sub_one_mul (hu' V) p]
    ring)) hzero
  have hdiv' : (∫ V, particleDivergence X i V * P V ^ p) =
      ∫ V, P V ^ (p-1) * ⟪P V,particleDivergence X i V⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [hP.pos] with V hv
    rw [← rpow_sub_one_mul hv p,RCLike.inner_apply,starRingEnd_apply,star_trivial]
    ring
  have hgrad' : (∫ V, ⟪(p • A) V i,X V⟫_ℝ * P V ^ p) =
      p * ∫ V, P V ^ (p-1) * ⟪P V • A V i,X V⟫_ℝ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hP.pos] with V hv
    rw [← rpow_sub_one_mul hv p,Pi.smul_apply,Pi.smul_apply,
      real_inner_smul_left,real_inner_smul_left]
    ring
  rw [hdiv',hgrad']
  exact eq_neg_of_add_eq_zero_left hid

end FengWangKac.Sharp
