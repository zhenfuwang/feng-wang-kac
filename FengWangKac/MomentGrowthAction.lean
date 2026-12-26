import FengWangKac.MomentGrowthPair
import FengWangKac.MomentGrowthDerivatives

/-!
# Uniform bound on the polynomial moment derivative

The adjoint generator from the compact weak formulation is evaluated on
the unbounded polynomial test. The result is the signed pair integral
estimated by symmetrization, with no assumption on the decay of the
derivatives of the density.
-/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped InnerProductSpace

namespace FengWangKac.MomentGrowth

open WeakTimeMass

variable {f : Velocity → ℝ} {K : ℝ} {n : ℕ} {σ : Velocity → DiffusionFrame}

theorem Data.scalar_integrable (h : Data n K f) (v p : Velocity) :
    Integrable (fun w => coulombScalar p (v-w) * f w) := by
  have hi := (h.singular_bound zero_lt_one v).1
  have hm : Measurable (fun w => coulombScalar p (v-w)) := by unfold coulombScalar; fun_prop
  refine ((h.integrable.add'' hi).const_mul ‖p‖).mono'
    (hm.aestronglyMeasurable.mul h.integrable.aestronglyMeasurable) ?_
  filter_upwards [ae_velocity_ne v] with w hw
  have hd := norm_sub_pos_iff.mpr hw
  have he : (‖v-w‖ ^ 2)⁻¹ ≤ 1 + singular 1 (v-w) := by
    rcases le_total ‖v-w‖ 1 with h' | h'
    · rw [singular,Set.indicator_of_mem (by simpa using h' : v-w ∈ closedBall (0 : Velocity) 1)]
      exact le_add_of_nonneg_left zero_le_one
    · exact (inv_le_one_of_one_le₀ (one_le_pow₀ h')).trans
        (le_add_of_nonneg_right (singular_nonneg _ _))
  rw [norm_mul,Real.norm_of_nonneg (h.nonneg w),coulombScalar,norm_div,
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖v-w‖ ^ 3),Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _)
    (by positivity)) (h.nonneg _)).trans ?_
  have hz : ‖v-w‖ * ‖p‖ / ‖v-w‖ ^ 3 = ‖p‖ * (‖v-w‖ ^ 2)⁻¹ := by field_simp
  rw [hz]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (norm_nonneg p))
    (h.nonneg _)).trans_eq ?_
  ring

private theorem drift_expand (n : ℕ) (v z : Velocity) :
    (∑ j : Fin 3, fderiv ℝ (power (n+4)) v (EuclideanSpace.single j 1) *
      coulombScalar (EuclideanSpace.single j 1) z) =
    ((n:ℝ)+4) * bracket v ^ (n+2) * coulombScalar v z := by
  have he : (∑ j, v j * z j) = ⟪z,v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  have hd (p : Velocity) : fderiv ℝ (power (n+4)) v p =
      ((n:ℝ)+4) * bracket v ^ (n+2) * ⟪v,p⟫_ℝ := power_D n v p
  simp only [hd,coulombScalar,EuclideanSpace.inner_single_right,starRingEnd_apply,
    star_trivial,one_mul,← mul_div_assoc,← sum_div,mul_assoc,← mul_sum,he]

theorem Data.action_eq (h : Data n K f) (v : Velocity)
    (hσ : ∀ p, frameQuadratic (σ v) p = landauQuadratic f v p) :
    action f (power (n+4)) σ v = ((n:ℝ)+4) * ∫ w, directed n v w * f w := by
  let e := fun j : Fin 3 => EuclideanSpace.single j (1:ℝ)
  have hi (j) := (h.scalar_integrable v (e j)).const_mul (fderiv ℝ (power (n+4)) v (e j))
  have hd : (∑ j, fderiv ℝ (power (n+4)) v (e j) * coulombMoment f v (e j)) =
      ((n:ℝ)+4) * bracket v ^ (n+2) * coulombMoment f v v := by
    simp only [coulombMoment,← integral_const_mul]
    rw [← integral_finset_sum _ fun i _ => hi i]
    simp only [← mul_assoc,← sum_mul,e,drift_expand]
  have hq := MomentCoefficient.kernel_integrable h.K_nonneg h.integrable h.nonneg h.bounded v
  obtain ⟨ht,he⟩ := frameTrace_eq_integral v hq _ hσ
  have hv := (hq v).const_mul (((n:ℝ)+2) * bracket v ^ n)
  have hz := ht.const_mul (bracket v ^ (n+2))
  have hw := (h.scalar_integrable v v).const_mul (4 * bracket v ^ (n+2))
  rw [action,power_laplacian,hd,hσ,he]
  have hm (w) : directed n v w * f w =
      ((n:ℝ)+2) * bracket v ^ n * (⟪v,coulomb (v-w) v⟫_ℝ * f w) +
      bracket v ^ (n+2) * (2 / ‖v-w‖ * f w) -
      4 * bracket v ^ (n+2) * (coulombScalar v (v-w) * f w) := by
    rw [directed_eq]
    ring
  simp_rw [hm]
  rw [integral_sub (hv.add'' hz) hw,integral_add hv hz,integral_const_mul,integral_const_mul,
    integral_const_mul]
  unfold landauQuadratic coulombMoment
  ring

theorem Data.action_bound (h : Data n K f)
    (hσ : ∀ v p, frameQuadratic (σ v) p = landauQuadratic f v p) :
    Integrable (fun v => f v * action f (power (n+4)) σ v) ∧
    (∫ v, f v * action f (power (n+4)) σ v) ≤ ((n:ℝ)+4) * bound n K := by
  have hi := h.product_directed
  have he (v : Velocity) : f v * action f (power (n+4)) σ v =
      ((n:ℝ)+4) * ∫ w, weighted f (directed n) (v,w) := by
    rw [h.action_eq v (hσ v),mul_left_comm]
    simp only [weighted,integral_const_mul]
  simp_rw [he]
  refine ⟨hi.integral_prod_left.const_mul _,?_⟩
  rw [integral_const_mul,← integral_prod _ hi]
  exact mul_le_mul_of_nonneg_left h.pair (by positivity)

end FengWangKac.MomentGrowth
