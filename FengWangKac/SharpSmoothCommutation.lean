import FengWangKac.SharpSmoothCoefficient
import FengWangKac.CoulombTraceTransfer
import FengWangKac.LandauBilinear

/-!
# Commutation with the singular matrix and drift

The integral of the absolute value of each translated Coulomb
convolution is bounded uniformly in the translation. Fubini then
moves the compactly supported mollifier to the background density.
-/

noncomputable section
open MeasureTheory Real Metric Set
open scoped InnerProductSpace

namespace FengWangKac.Sharp

variable {k f : Velocity → ℝ} {l L : ℝ}

theorem PairKernel.commute (hk : PairKernel k) (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hc : Continuous f) (h : ℝ) (v : Velocity) :
    smooth h (coeff k f) v = coeff k (smooth h f) v := by
  let J := fun a : Velocity × Velocity => kernel a.1 * (k a.2 * f (v - h • a.1 - a.2))
  have hj : Measurable J :=
    (kernel_smooth.continuous.measurable.comp measurable_fst).mul
      ((hk.measurable.comp measurable_snd).mul
        (hc.measurable.comp ((measurable_const.sub (measurable_const.smul measurable_fst)).sub
          measurable_snd)))
  have hu (w) : ‖f w‖ ≤ L * exp (-l * ‖w‖ ^ 2) := by
    rw [Real.norm_of_nonneg (hf.pos w).le]
    exact (hf.pointwise_bounds hc w).2
  have hd := hk.dominated hl hL.le hc hu
  have hi : Integrable J (volume.prod volume) := by
    refine (integrable_prod_iff hj.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y => ?_,?_⟩
    · exact ((hd (v-h • y)).1.const_mul (kernel y))
    refine (kernel_integrable.mul_const (L * fluxEnvelopeMass l)).mono'
      hj.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [J, norm_mul (kernel y), Real.norm_of_nonneg (kernel_nonneg y),integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hd (v-h • y)).2 (kernel_nonneg _)
  have he : smooth h (coeff k f) v = ∫ y, ∫ z, J (y,z) := by
    unfold smooth
    simp only [smul_eq_mul,J,integral_const_mul,PairKernel.integral]
  rw [he,integral_integral_swap hi,PairKernel.integral]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [smooth,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [J,smul_eq_mul]
  rw [sub_right_comm v,mul_left_comm]

theorem drift_kernel {p : Velocity} (hp : ‖p‖ = 1) : PairKernel (coulombScalar p) := by
  constructor
  · unfold coulombScalar
    fun_prop
  intro z
  have hb : ‖coulombScalar p z‖ ≤ (‖z‖ ^ 2)⁻¹ := by
    by_cases hz : z = 0
    · simp [hz,coulombScalar]
    have hn := norm_pos_iff.mpr hz
    rw [coulombScalar,norm_div,Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) 3),Real.norm_eq_abs]
    refine (div_le_div_of_nonneg_right (abs_real_inner_le_norm z p) (pow_nonneg (norm_nonneg z) 3)).trans_eq ?_
    rw [hp]
    field_simp
  refine hb.trans ?_
  by_cases hz : z ∈ closedBall (0 : Velocity) 1
  · rw [fluxSingularity,indicator_of_mem hz]
    exact le_add_of_nonneg_left zero_le_one
  rw [fluxSingularity,indicator_of_notMem hz,add_zero]
  rw [mem_closedBall,dist_zero_right,not_le] at hz
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hz.le)

theorem matrix_kernel {p q : Velocity} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    PairKernel (fun z => ⟪p,coulomb z q⟫_ℝ) := by
  constructor
  · unfold coulomb
    fun_prop
  intro z
  have hb : ‖⟪p,coulomb z q⟫_ℝ‖ ≤ 1 / ‖z‖ := by
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hp,one_mul,← hq]
    exact norm_coulomb_le _ _
  refine hb.trans ?_
  by_cases hz : z ∈ closedBall (0 : Velocity) 1
  · rw [fluxSingularity,indicator_of_mem hz]
    refine le_add_of_nonneg_of_le zero_le_one ?_
    rw [mem_closedBall,dist_zero_right] at hz
    by_cases h₀ : z = 0
    · simp [h₀]
    rw [← one_div (‖z‖ ^ 2)]
    exact one_div_le_one_div_of_le (pow_pos (norm_pos_iff.mpr h₀) 2)
      (by nlinarith [norm_nonneg z])
  rw [fluxSingularity,indicator_of_notMem hz,add_zero]
  rw [mem_closedBall,dist_zero_right,not_le] at hz
  exact div_le_self zero_le_one hz.le

end FengWangKac.Sharp
