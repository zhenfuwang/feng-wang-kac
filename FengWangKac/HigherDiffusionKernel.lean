import FengWangKac.LandauSecondTransfer
import FengWangKac.BernsteinMixed
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Far part of the differentiated Coulomb kernel

For Lemma 2.7 the first derivative of the kernel is split at a fixed
distance from its singularity. The far part is smooth everywhere.
Its exact homogeneity outside a ball survives differentiation, lowering
the degree by one each time. This supplies all orders of spatial decay.
-/

noncomputable section
open Real Filter Set Metric
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.HigherDiffusion
open Bernstein

variable {m : ℕ} {g : Velocity → ℝ}

/-- Smooth with homogeneity of degree `-m` beyond radius two. -/
structure Tail (m : ℕ) (g : Velocity → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  scale : ∀ z, 2 < ‖z‖ → ∀ a : ℝ, 1 ≤ a → g (a • z) = g z / a ^ m

private theorem d_scale (q : Velocity) {z : Velocity} {a : ℝ} (ha : 0 < a)
    (hz : DifferentiableAt ℝ g z) (haz : DifferentiableAt ℝ g (a • z))
    (he : (fun x => g (a • x)) =ᶠ[𝓝 z] fun x => g x / a ^ m) :
    D q g (a • z) = D q g z / a ^ (m+1) := by
  have hi := haz.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul a)
  have hj := hz.hasFDerivAt.const_mul (a ^ m)⁻¹
  have hh := hi.congr_of_eventuallyEq (f₁ := fun x => (a ^ m)⁻¹ * g x)
    (by simpa only [Function.comp_def, id_eq, div_eq_inv_mul] using he.symm)
  have hq := congrArg (fun L : Velocity →L[ℝ] ℝ => L q) (hh.unique hj)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at hq
  unfold D
  rw [pow_succ, ← div_div, eq_div_iff ha.ne', mul_comm, div_eq_inv_mul]
  exact hq

theorem Tail.derivative (h : Tail m g) (q : Velocity) : Tail (m+1) (D q g) := by
  refine ⟨smooth_D h.smooth q, fun z hz a ha => ?_⟩
  have hd := h.smooth.differentiable (by simp)
  apply d_scale q (zero_lt_one.trans_le ha) (hd z) (hd _)
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with x hx
  exact h.scale x hx a ha

theorem Tail.bound (h : Tail m g) :
    ∃ C > (0 : ℝ), ∀ z, ‖g z‖ * bracket z ^ m ≤ C := by
  have hb : Continuous (fun x => g x * bracket x ^ m) := by
    have hg := h.smooth.continuous
    unfold bracket
    fun_prop
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Velocity) 3).exists_bound_of_continuousOn
    hb.continuousOn
  have hnear (x : Velocity) (hx : ‖x‖ ≤ 3) : ‖g x‖ * bracket x ^ m ≤ |B| + 1 := by
    have h' := hB x (by simpa using hx)
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (bracket_pos x).le m)] at h'
    exact h'.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro z
  rcases le_total ‖z‖ 3 with hz | hz
  · exact hnear _ hz
  let a := ‖z‖ / 3
  have ha : 1 ≤ a := by unfold a; linarith
  have ha' := zero_lt_one.trans_le ha
  let y := a⁻¹ • z
  have hy : ‖y‖ = 3 := by
    unfold y
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha'.le, ← div_eq_inv_mul, div_eq_iff ha'.ne']
    unfold a
    ring
  have he : a • y = z := smul_inv_smul₀ ha'.ne' _
  have hbr : bracket z ≤ a * bracket y := by
    apply le_of_sq_le_sq _ (mul_nonneg ha'.le (bracket_pos _).le)
    rw [bracket_sq, mul_pow, bracket_sq, ← he, norm_smul, Real.norm_of_nonneg ha'.le, mul_pow]
    nlinarith only [ha]
  have hx : g z = g y / a ^ m := by
    rw [← he, h.scale y (by rw [hy]; norm_num) a ha]
  refine le_trans ?_ (hnear y hy.le)
  rw [hx, norm_div, Real.norm_of_nonneg (pow_nonneg ha'.le _)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos z).le hbr m)
    (by positivity : 0 ≤ ‖g y‖ / a ^ m)).trans_eq ?_
  rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero m ha'.ne')]

def far (p q z : Velocity) :=
  smoothTransition (‖z‖ ^ 2 - 1) * D q (landauKernel p) z

private theorem kernel_smooth (p : Velocity) {z : Velocity} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (landauKernel p) z := by
  have hi : ContDiffAt ℝ ∞ (fun x : Velocity => x) z := contDiffAt_id
  have hn := hi.norm ℝ hz
  have hp : ContDiffAt ℝ ∞ (fun _ : Velocity => p) z := contDiffAt_const
  have hn₀ := norm_ne_zero_iff.mpr hz
  exact hp.inner ℝ ((hn.inv hn₀).smul
    (hp.sub (((hi.inner ℝ hp).div (hn.pow 2) (pow_ne_zero _ hn₀)).smul hi)))

private theorem kernel_scale (p z : Velocity) {a : ℝ} (ha : 0 < a) :
    landauKernel p (a • z) = landauKernel p z / a := by
  rw [landauKernel, landauKernel, coulomb_quadratic, coulomb_quadratic, map_smul,
    LinearMap.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg ha.le, mul_pow, mul_pow]
  by_cases hz : ‖z‖ = 0
  · simp [hz]
  field_simp

theorem far_eq (p q : Velocity) {z : Velocity} (hz : 2 < ‖z‖) :
    far p q z = D q (landauKernel p) z := by
  rw [far, smoothTransition.one_of_one_le (by nlinarith), one_mul]

theorem far_tail (p q : Velocity) : Tail 2 (far p q) := by
  constructor
  · refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z = 0
    · subst z
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖(0 : Velocity)‖ < 1 by simp))] with x hx
      rw [far, smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x]), zero_mul]
    have ht : ContDiff ℝ ∞ (fun x : Velocity => smoothTransition (‖x‖ ^ 2 - 1)) :=
      smoothTransition.contDiff.comp ((contDiff_id.norm_sq ℝ).sub contDiff_const)
    exact ht.contDiffAt.mul (((kernel_smooth p hz).fderiv_right (by simp)).clm_apply
      contDiffAt_const)
  · intro z hz a ha
    have ha' := zero_lt_one.trans_le ha
    have hx : 2 < ‖a • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg ha'.le]
      exact hz.trans_le (le_mul_of_one_le_left (norm_nonneg _) ha)
    rw [far_eq _ _ hx, far_eq _ _ hz]
    refine d_scale (m := 1) q ha' (landauKernel_diff _ (norm_pos_iff.mp (zero_lt_two.trans hz)))
      (landauKernel_diff _ (norm_pos_iff.mp (zero_lt_two.trans hx))) ?_
    filter_upwards with x
    rw [pow_one, kernel_scale _ _ ha']

end FengWangKac.HigherDiffusion
