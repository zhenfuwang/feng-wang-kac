import FengWangKac.BernsteinMixed
import FengWangKac.CoulombTraceTransfer
import FengWangKac.LandauUpper

/-!
# Uniform estimates on dilated test functions

Under a Gaussian upper envelope, the trace of the diffusion matrix
and all components of the Coulomb drift are bounded independently of
the total mass. For a smooth compactly supported test at scale r the
two parts of the adjoint equation therefore cost O(r²) and O(r).
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac

variable {g φ : Velocity → ℝ} {K a : ℝ}

/-- Bound for the inverse-square convolution without a mass assumption. -/
theorem FluxWeight.coulombMoment_bound (h : FluxWeight g K a) (v p : Velocity) :
    ‖coulombMoment g v p‖ ≤ ‖p‖ * (4 * K * fluxEnvelopeMass a) := by
  have he : ∀ᵐ w ∂volume, ‖coulombScalar p (v-w) * g w‖ ≤
      ‖p‖ * (4 * K / bracket v ^ 2) * fluxEnvelope a v w := by
    filter_upwards [h.inverse_distance_bounds v, ae_velocity_ne v] with w hw hne
    have hn := norm_sub_pos_iff.mpr hne
    rw [norm_mul, coulombScalar, norm_div, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
      Real.norm_eq_abs, mul_assoc ‖p‖]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (abs_real_inner_le_norm _ _) (by positivity)) (norm_nonneg _)).trans ?_
    convert mul_le_mul_of_nonneg_left hw.2 (norm_nonneg p) using 1
    field_simp
  refine (norm_integral_le_of_norm_le ((fluxEnvelope_integrable h.pos v).const_mul _) he).trans ?_
  rw [integral_const_mul, integral_fluxEnvelope h.pos,mul_assoc]
  have hm := fluxEnvelopeMass_nonneg h.pos
  have hk := h.nonneg
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_self (by positivity) (one_le_pow₀ (bracket_ge_one _))) hm) (norm_nonneg _)

namespace WeakTimeMass

private theorem trace_bound (h : FluxWeight g K a) (v : Velocity) (S : DiffusionFrame)
    (hs : ∀ p, frameQuadratic S p = landauQuadratic g v p) :
    frameTrace S ≤ 3 * (2 * K * fluxEnvelopeMass a) := by
  have hm := fluxEnvelopeMass_nonneg h.pos
  have hk := h.nonneg
  rw [frameTrace_eq_sum_basis]
  calc
    _ ≤ ∑ _ : Fin 3, 2 * K * fluxEnvelopeMass a := by
      apply sum_le_sum
      intro i _
      rw [hs]
      refine (le_abs_self _).trans ((h.landau_upper v _).trans ?_)
      rw [EuclideanSpace.norm_single,norm_one,one_pow,mul_one]
      exact div_le_self (by positivity) (bracket_ge_one v)
    _ = _ := by simp

private theorem scaled_first (h : ContDiff ℝ ∞ φ)
    {B : ℝ} (hb : ∀ x, ‖fderiv ℝ φ x‖ ≤ B)
    {r : ℝ} (hr : 0 < r) (v p : Velocity) :
    ‖fderiv ℝ (fun x => φ (r • x)) v p‖ ≤ B * (r * ‖p‖) := by
  let L := r • ContinuousLinearMap.id ℝ Velocity
  have he := ((h.differentiable (by simp) (r • v)).hasFDerivAt.comp v L.hasFDerivAt).fderiv
  change ‖fderiv ℝ (φ ∘ (fun w : Velocity => r • w)) v p‖ ≤ _
  rw [he]
  change ‖fderiv ℝ φ (r • v) (r • p)‖ ≤ _
  refine ((fderiv ℝ φ (r • v)).le_of_opNorm_le (hb _) _).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg hr.le]

private theorem scaled_second (h : ContDiff ℝ ∞ φ)
    {M : ℝ} (hm : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M)
    {r : ℝ} (hr : 0 < r) (v p : Velocity) :
    ‖directionalSecond (fun x => φ (r • x)) v p‖ ≤ M * r ^ 2 * ‖p‖ ^ 2 := by
  have he : directionalSecond (fun x => φ (r • x)) v p =
      directionalSecond φ (r • v) (r • p) := by
    simp only [directionalSecond,smul_add,smul_comm r _ p]
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (r • v)
  have he' : directionalSecond φ (r • v) (r • p) =
      fderiv ℝ (fderiv ℝ φ) (r • v) (r • p) (r • p) := by
    rw [Bernstein.directionalSecond_D h]
    unfold Bernstein.D
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (r • p) (r • v))).fderiv]
    simp
  rw [he,he']
  have hb := (fderiv ℝ (fderiv ℝ φ) (r • v)).le_of_opNorm_le (hm _) (r • p)
  refine ((fderiv ℝ (fderiv ℝ φ) (r • v) (r • p)).le_of_opNorm_le hb _).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg hr.le]
  ring

private theorem laplacian_bound (h : FluxWeight g K a) (v : Velocity) (S : DiffusionFrame)
    (hs : ∀ p, frameQuadratic S p = landauQuadratic g v p)
    (hφ : ContDiff ℝ ∞ φ) {M : ℝ} (hm : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M)
    {r : ℝ} (hr : 0 < r) :
    ‖frameLaplacian S (fun x => φ (r • x)) v‖ ≤
      M * r ^ 2 * (3 * (2 * K * fluxEnvelopeMass a)) := by
  have hM := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hm 0)
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ =>
    scaled_second hφ hm hr v (S i))).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (trace_bound h v S hs) (by positivity)

/-- Uniform generator bound for dilations of any fixed smooth compact test. -/
theorem action_bound (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hK : 0 ≤ K) (ha : 0 < a) :
    ∃ C ≥ (0 : ℝ), ∀ g, FluxWeight g K a → ∀ v S,
      (∀ p, frameQuadratic S p = landauQuadratic g v p) →
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        ‖frameLaplacian S (fun x => φ (r • x)) v -
          4 * ∑ j : Fin 3, fderiv ℝ (fun x => φ (r • x)) v (EuclideanSpace.single j 1) *
            coulombMoment g v (EuclideanSpace.single j 1)‖ ≤ C * r := by
  obtain ⟨M,hm⟩ := ((hc.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous
    ((hφ.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp))
  obtain ⟨B,hb⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv (by simp))
  have hM := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hm 0)
  have hB := (norm_nonneg (fderiv ℝ φ 0)).trans (hb 0)
  have he := fluxEnvelopeMass_nonneg ha
  refine ⟨(6 * M + 48 * B) * K * fluxEnvelopeMass a,by positivity,fun g hg v S hS r hr hr' => ?_⟩
  have hd : ‖∑ j : Fin 3, fderiv ℝ (fun x => φ (r • x)) v (EuclideanSpace.single j 1) *
            coulombMoment g v (EuclideanSpace.single j 1)‖ ≤
        3 * (B * r * (4 * K * fluxEnvelopeMass a)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 3, B * r * (4 * K * fluxEnvelopeMass a) := by
        refine sum_le_sum fun i _ => ?_
        rw [norm_mul]
        have h₁ := scaled_first hφ hb hr v (EuclideanSpace.single i 1)
        have h₂ := hg.coulombMoment_bound v (EuclideanSpace.single i 1)
        simp only [EuclideanSpace.norm_single,norm_one,mul_one,one_mul] at h₁ h₂
        exact mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
      _ = _ := by simp
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  refine (add_le_add (laplacian_bound hg v S hS hφ hm hr)
    (mul_le_mul_of_nonneg_left hd (by norm_num))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (pow_le_of_le_one hr.le hr' (by decide : 2 ≠ 0))
    (by positivity : 0 ≤ 6 * M * K * fluxEnvelopeMass a)]

end WeakTimeMass
end FengWangKac
