import FengWangKac.MomentGrowthUpper

/-!
# Cancellation for the energy test

The action of the adjoint equation on the squared bracket is a signed
difference of the kinetic energies divided by the cubed separation.
After multiplication by both densities it is antisymmetric. The two
Gaussian inverse-distance estimates justify exchanging the variables.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac.MomentGrowth

open WeakTimeMass Bernstein

variable {g : Velocity → ℝ} {σ : Velocity → DiffusionFrame} {B a : ℝ}

theorem kinetic_first (v p : Velocity) :
    fderiv ℝ (power 2) v p = 2 * ⟪v,p⟫_ℝ := by
  simpa using power_first 0 v p

theorem kinetic_second (v p : Velocity) :
    directionalSecond (power 2) v p = 2 * ‖p‖ ^ 2 := by
  have he : D p (power 2) = fun x => 2 * ⟪x,p⟫_ℝ := funext fun x => kinetic_first x p
  have h₂ : DifferentiableAt ℝ (fun x => ⟪x,p⟫_ℝ) v :=
    differentiableAt_id.inner ℝ (differentiableAt_const _)
  have h₃ : fderiv ℝ (fun x => ⟪x,p⟫_ℝ) v p = ‖p‖ ^ 2 := by
    change D p (fun x => ⟪id x,p⟫_ℝ) v = _
    rw [D_inner_const differentiableAt_id]
    simp [D,real_inner_self_eq_norm_sq]
  rw [directionalSecond_D (power_smooth _),he,D,fderiv_const_mul h₂,
    ContinuousLinearMap.smul_apply,smul_eq_mul,h₃]

def kineticKernel (v w : Velocity) := 2 * (2 / ‖v-w‖) - 8 * coulombScalar v (v-w)

theorem kinetic_swap (v w : Velocity) : kineticKernel w v = -kineticKernel v w := by
  by_cases h : v = w
  · simp [h,kineticKernel,coulombScalar]
  have hd := norm_sub_pos_iff.mpr h
  have he : ⟪v-w,v⟫_ℝ - ⟪v-w,w⟫_ℝ = ‖v-w‖ ^ 2 := by
    rw [← inner_sub_right,real_inner_self_eq_norm_sq]
  rw [kineticKernel,kineticKernel,coulombScalar,coulombScalar,← neg_sub v w,norm_neg,inner_neg_left]
  field_simp
  linarith only [he]

theorem kinetic_action (hw : FluxWeight g B a)
    (hq : ∀ v p, Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * g w))
    (hσ : ∀ v p, frameQuadratic (σ v) p = landauQuadratic g v p) (v : Velocity) :
    action g (power 2) σ v = ∫ w, kineticKernel v w * g w := by
  let e := fun j : Fin 3 => EuclideanSpace.single j (1:ℝ)
  have hi (j) := (hw.moment_integrable v (e j)).const_mul (fderiv ℝ (power 2) v (e j))
  have hd : (∑ j, fderiv ℝ (power 2) v (e j) * coulombMoment g v (e j)) =
      2 * coulombMoment g v v := by
    simp only [coulombMoment,← integral_const_mul]
    rw [← integral_finset_sum _ fun i _ => hi i]
    apply integral_congr_ae
    filter_upwards with w
    have he : (∑ j, v j * (v-w) j) = ⟪v-w,v⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
      rfl
    simp only [← mul_assoc,← sum_mul]
    simp only [e,kinetic_first,coulombScalar,
      EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul,← mul_div_assoc,
      ← sum_div,mul_assoc,← mul_sum,he]
  obtain ⟨ht,he⟩ := frameTrace_eq_integral v (hq v) _ (hσ v)
  have hl : frameLaplacian (σ v) (power 2) v = 2 * frameTrace (σ v) := by
    simp only [frameLaplacian,kinetic_second,frameTrace,mul_sum]
  rw [action,hl,hd,he]
  simp_rw [kineticKernel,sub_mul,mul_assoc]
  rw [integral_sub (ht.const_mul 2) ((hw.moment_integrable v v).const_mul 8),
    integral_const_mul,integral_const_mul]
  unfold coulombMoment
  ring

theorem kinetic_majorant (hw : FluxWeight g B a) (v : Velocity) :
    ∀ᵐ w ∂volume, ‖kineticKernel v w * g w‖ ≤ (40 * B) * fluxEnvelope a v w := by
  have hB := hw.nonneg
  have hv := bracket_pos v
  filter_upwards [hw.inverse_distance_bounds v,ae_velocity_ne v] with w hw' hne
  have h₀ := fluxEnvelope_nonneg a v w
  have ht := norm_sub_pos_iff.mpr hne
  have h₁ := hw'.1.trans (mul_le_mul_of_nonneg_right
    (div_le_self (by positivity) (bracket_ge_one v)) h₀)
  have h₂ : ‖v‖ * (‖g w‖ / ‖v-w‖ ^ 2) ≤ 4 * B * fluxEnvelope a v w := by
    refine (mul_le_mul (norm_le_bracket v) hw'.2 (by positivity) hv.le).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ h₀
    field_simp
    exact le_mul_of_one_le_left hB (bracket_ge_one v)
  have h₃ : |coulombScalar v (v-w)| * ‖g w‖ ≤ 4 * B * fluxEnvelope a v w := by
    rw [coulombScalar,abs_div,abs_of_nonneg (by positivity : 0 ≤ ‖v-w‖ ^ 3)]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _)
      (by positivity)) (norm_nonneg _)).trans ?_
    exact le_trans (le_of_eq (by field_simp)) h₂
  rw [norm_mul,Real.norm_eq_abs (kineticKernel v w),kineticKernel]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (norm_nonneg _)).trans ?_
  rw [abs_mul 8,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8),
    abs_of_nonneg (by positivity : 0 ≤ 2 * (2 / ‖v-w‖))]
  simp only [div_eq_mul_inv] at h₁ ⊢
  linarith only [h₁,h₃]

theorem kinetic_integral (hw : FluxWeight g B a) (hg : Continuous g) (hi : Integrable g) :
    Integrable (weighted g kineticKernel) (volume.prod volume) := by
  have hm : Measurable (weighted g kineticKernel) := by
    unfold weighted kineticKernel coulombScalar
    fun_prop
  have hi' (v : Velocity) : Integrable (fun w => weighted g kineticKernel (v,w)) := by
    refine ((fluxEnvelope_integrable hw.pos v).const_mul (‖g v‖ * (40 * B))).mono'
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [kinetic_majorant hw v] with w hw'
    rw [weighted,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hw' (norm_nonneg _)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ hi',?_⟩
  refine ((hi.norm.mul_const (40 * B)).mul_const (fluxEnvelopeMass a)).mono'
    hm.aestronglyMeasurable.norm.integral_prod_right' ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine (integral_mono_ae (hi' v).norm
    ((fluxEnvelope_integrable hw.pos v).const_mul (‖g v‖ * (40 * B))) ?_).trans_eq ?_
  · filter_upwards [kinetic_majorant hw v] with w hw'
    simp only [weighted,norm_mul (g v),mul_assoc ‖g v‖]
    exact mul_le_mul_of_nonneg_left hw' (norm_nonneg _)
  · rw [integral_const_mul,integral_fluxEnvelope hw.pos]

theorem kinetic_zero (hw : FluxWeight g B a) (hg : Continuous g) (hi : Integrable g)
    (hq : ∀ v p, Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * g w))
    (hσ : ∀ v p, frameQuadratic (σ v) p = landauQuadratic g v p) :
    Integrable (fun v => g v * action g (power 2) σ v) ∧
      (∫ v, g v * action g (power 2) σ v) = 0 := by
  have hp := kinetic_integral hw hg hi
  have he (v : Velocity) : (∫ w, weighted g kineticKernel (v,w)) = g v * action g (power 2) σ v := by
    simp only [weighted,integral_const_mul,kinetic_action hw hq hσ]
  have hs : (fun p => weighted g kineticKernel p.swap) =
      fun p => -weighted g kineticKernel p := by
    funext p
    simp only [weighted,Prod.fst_swap,Prod.snd_swap]
    rw [kinetic_swap p.1 p.2]
    ring
  have hz := integral_prod_swap (μ := volume) (ν := volume) (weighted g kineticKernel)
  rw [hs,integral_neg,integral_prod _ hp] at hz
  simp_rw [he] at hz
  exact ⟨hp.integral_prod_left.congr (ae_of_all _ he),by linarith only [hz]⟩

end FengWangKac.MomentGrowth
