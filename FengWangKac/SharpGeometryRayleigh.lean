import FengWangKac.SharpCoercivity
import FengWangKac.Macroscopic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Least eigenvalue for the weighted affine moments

Use the Rayleigh quotient on the unit sphere. The bound passes from a
subsample to the entire configuration and controls the centered covariance.
-/

noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace

namespace FengWangKac.Sharp

variable {N m : ℕ}

/-- Coefficients of translation and dilation. -/
abbrev AffineMode := WithLp 2 (Velocity × ℝ)

namespace Geometry

def frame (v : Velocity) : AffineMode := WithLp.toLp 2 (v,1)

theorem frame_inner (v : Velocity) (q : AffineMode) :
    ⟪frame v,q⟫_ℝ = ⟪v,q.fst⟫_ℝ + q.snd := by
  simp [frame, WithLp.prod_inner_apply]

theorem frame_norm (v : Velocity) : ‖frame v‖ = bracket v := by
  have h : ‖frame v‖ ^ 2 = bracket v ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2,bracket,Real.sq_sqrt (by positivity)]
    simp [frame,add_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (bracket_pos _).le).mp h

theorem frame_continuous : Continuous frame :=
  (WithLp.prod_continuous_toLp 2 Velocity ℝ).comp (continuous_id.prodMk continuous_const)

/-- A single weighted observation of a scalar affine function. -/
def observation (q : AffineMode) (v : Velocity) : ℝ := weight v * ⟪frame v,q⟫_ℝ ^ 2

theorem observation_nonneg (q : AffineMode) (v : Velocity) : 0 ≤ observation q v :=
  mul_nonneg (weight_pos v).le (sq_nonneg _)

def empirical (V : Configuration N) (q : AffineMode) : ℝ :=
  (∑ i, observation q (V i)) / N

theorem empirical_nonneg (V : Configuration N) (q : AffineMode) : 0 ≤ empirical V q :=
  div_nonneg (sum_nonneg fun _ _ => observation_nonneg _ _) (Nat.cast_nonneg _)

theorem empirical_continuous :
    Continuous (fun z : Configuration N × AffineMode => empirical z.1 z.2) := by
  refine (continuous_finset_sum _ fun i _ => ?_).div_const _
  have hi := (continuous_apply i : Continuous fun V : Configuration N => V i).comp
    (continuous_fst (Y := AffineMode))
  exact (continuous_weight.comp hi).mul (((frame_continuous.comp hi).inner (𝕜 := ℝ) continuous_snd).pow 2)

theorem unit_nonempty : (Metric.sphere (0 : AffineMode) 1).Nonempty := by
  refine ⟨frame 0,?_⟩
  simp [frame_norm,bracket]

end Geometry
open Geometry

/-- The least eigenvalue of the empirical weighted affine moment matrix. -/
def ell (V : Configuration N) : ℝ :=
  sInf (empirical V '' Metric.sphere (0 : AffineMode) 1)

theorem ell_le (V : Configuration N) {q : AffineMode} (hq : ‖q‖ = 1) :
    ell V ≤ empirical V q := by
  refine csInf_le ⟨0,?_⟩ ⟨q,by simpa [Metric.mem_sphere] using hq,rfl⟩
  rintro _ ⟨r,_,rfl⟩
  exact empirical_nonneg _ _

theorem ell_attained (V : Configuration N) :
    ∃ q : AffineMode, ‖q‖ = 1 ∧ empirical V q = ell V := by
  have hc : Continuous (empirical V) := by
    unfold empirical observation
    exact (continuous_finset_sum _ fun i _ => continuous_const.mul
      ((continuous_const.inner (𝕜 := ℝ) continuous_id).pow 2)).div_const _
  obtain ⟨q,hq,hm⟩ := (isCompact_sphere _ _).exists_isMinOn unit_nonempty hc.continuousOn
  have ht : ‖q‖ = 1 := by simpa [Metric.mem_sphere] using hq
  refine ⟨q,ht,le_antisymm (le_csInf (unit_nonempty.image _) ?_) (ell_le _ ht)⟩
  rintro _ ⟨r,hr,rfl⟩
  exact hm hr

theorem ell_nonneg (V : Configuration N) : 0 ≤ ell V := by
  obtain ⟨q,_,h⟩ := ell_attained V
  exact (empirical_nonneg V q).trans_eq h

theorem measurable_ell : Measurable (ell : Configuration N → ℝ) := by
  refine UpperSemicontinuous.measurable ?_
  intro V r hr
  obtain ⟨q,hq,he⟩ := ell_attained V
  have hc : Continuous (fun U : Configuration N => empirical U q) := by
    unfold empirical observation
    exact (continuous_finset_sum _ fun i _ => (continuous_weight.comp (continuous_apply i)).mul
      (((frame_continuous.comp (continuous_apply i)).inner (𝕜 := ℝ) continuous_const).pow 2)).div_const _
  exact ((hc.continuousAt.eventually (gt_mem_nhds (he.trans_lt hr)))).mono
    fun U hU => (ell_le U hq).trans_lt hU

theorem ell_rayleigh (V : Configuration N) (q : AffineMode) :
    ell V * ‖q‖ ^ 2 ≤ empirical V q := by
  by_cases hq : q = 0
  · rw [hq,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact empirical_nonneg _ _
  have hn := norm_pos_iff.mpr hq
  have h := ell_le V (q := ‖q‖⁻¹ • q) (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne'])
  have e : empirical V (‖q‖⁻¹ • q) = empirical V q / ‖q‖ ^ 2 := by
    simp only [empirical,observation,real_inner_smul_right,mul_pow,inv_pow]
    simp_rw [mul_left_comm (weight _) ((‖q‖ ^ 2)⁻¹),← mul_sum]
    ring
  exact (le_div_iff₀ (by positivity)).mp (h.trans_eq e)

theorem ell_lower (V : Configuration N) (σ : Fin m ↪ Fin N) :
    (m : ℝ) / N * ell (V ∘ σ) ≤ ell V := by
  obtain ⟨q,hq,he⟩ := ell_attained V
  rw [← he]
  refine (mul_le_mul_of_nonneg_left (ell_le _ hq) (by positivity : 0 ≤ (m : ℝ) / N)).trans ?_
  by_cases hm : m = 0
  · simp only [hm,Nat.cast_zero,zero_div,zero_mul]
    exact empirical_nonneg _ _
  have hs : (∑ i, observation q (V (σ i))) ≤ ∑ j, observation q (V j) := by
    simpa only [sum_map] using sum_le_univ_sum_of_nonneg (s := univ.map σ)
      (fun j => observation_nonneg q (V j))
  rw [empirical,empirical,div_mul_eq_mul_div,mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)

theorem ell_le_mass (V : Configuration N) :
    ell V ≤ (∑ i, particleWeights V i) / N := by
  have h := ell_le V (q := frame 0) (by simp [frame_norm,bracket])
  simpa [empirical,observation,frame_inner,frame,particleWeights] using h

theorem ell_le_covariance (V : Configuration N) :
    ell V ≤ covarianceKappa (particleWeights V) (centered (particleWeights V) V) := by
  let w := particleWeights V
  let u := covarianceEigenbasis w (centered w V) 1
  let q : AffineMode := WithLp.toLp 2 (u,-⟪weightedMean w V,u⟫_ℝ)
  have hn : 1 ≤ ‖q‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change 1 ≤ ‖u‖ ^ 2 + _
    rw [show ‖u‖ = 1 from (covarianceEigenbasis w (centered w V)).orthonormal.1 1,one_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine le_add_of_le_of_nonneg (((le_mul_of_one_le_right (ell_nonneg V) hn).trans
    (ell_rayleigh V q)).trans_eq ?_)
    (covariance_eigenvalue_nonneg _ _ (fun i => (particleWeights_pos V i).le) 2)
  rw [covariance_eigenvalue_eq]
  simp only [empirical,observation,frame_inner,q,WithLp.toLp_fst,WithLp.toLp_snd,
    centered_apply,inner_add_left,inner_neg_left,sub_eq_add_neg,u,w,particleWeights]

/-- Anisotropic coercivity from the sole geometric parameter ℓ. -/
theorem coercivity_ell (V p : Configuration N) (hN : 0 < N) (hc : 0 < ell V) :
    ell V ^ 3 * (∑ i, metricSq (V i) (projected (particleWeights V) V p i)) ≤
      7 * collisionForm V p :=
  coercivity V p hN hc (ell_le_mass V) (ell_le_covariance V)

end FengWangKac.Sharp
