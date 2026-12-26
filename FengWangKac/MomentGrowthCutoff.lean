import FengWangKac.MomentGrowthAction

/-!
# Compact approximation of a polynomial moment test

The derivative of the dilated cutoff gains one power of its scale.
The same gain holds for one minus the cutoff at the expense of one
velocity weight. This permits passage to the limit on finite intervals
without a bound on spatial derivatives of the density at infinity.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac.MomentGrowth

open WeakTimeMass Bernstein

variable {f : Velocity → ℝ} {K a r : ℝ} {n : ℕ} {σ : Velocity → DiffusionFrame}

theorem cutoff_smooth (r : ℝ) : ContDiff ℝ ∞ (massCutoff r) :=
  (fluxCutoff_smooth 2).comp (contDiff_const.smul contDiff_id)

theorem cutoff_diff (hr : 0 < r) (v : Velocity) :
    |massCutoff r v - 1| ≤ r * bracket v := by
  have hv := bracket_pos v
  rcases le_total (r * bracket v) 1 with h | h
  · have he : ‖r • v‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg hr.le]
      exact (mul_le_mul_of_nonneg_left (norm_le_bracket _) hr.le).trans h
    have hc : bracket (r • v) ≤ 2 := by
      apply le_of_sq_le_sq _ zero_le_two
      rw [bracket_sq]
      linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2]
    rw [massCutoff,fluxCutoff_one hc,sub_self,abs_zero]
    positivity
  · apply le_trans _ h
    rw [abs_le,massCutoff]
    constructor <;> linarith only [fluxCutoff_nonneg 2 (r • v),fluxCutoff_le_one 2 (r • v)]

theorem cutoff_gradient :
    ∃ C ≥ (0:ℝ), ∀ r : ℝ, 0 < r → ∀ v, ‖gradient (massCutoff r) v‖ ≤ C * r := by
  obtain ⟨C,hC⟩ := (baseCutoff_compact.fderiv ℝ).exists_bound_of_continuous
    ((fluxCutoff_smooth 2).continuous_fderiv (by simp))
  refine ⟨C,(norm_nonneg _).trans (hC 0), fun r hr v => ?_⟩
  let L := r • ContinuousLinearMap.id ℝ Velocity
  have hd : fderiv ℝ (massCutoff r) v = (fderiv ℝ (fluxCutoff 2) (r • v)).comp L :=
    (((fluxCutoff_smooth 2).differentiable (by simp) (r • v)).hasFDerivAt.comp v L.hasFDerivAt).fderiv
  rw [gradient,LinearIsometryEquiv.norm_map,hd]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hC _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC 0)))
  rw [show L = r • ContinuousLinearMap.id ℝ Velocity from rfl,
    norm_smul,ContinuousLinearMap.norm_id,mul_one,Real.norm_of_nonneg hr.le]

theorem action_product {φ χ : Velocity → ℝ} (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ)
    (f : Velocity → ℝ) (σ : Velocity → DiffusionFrame) (v : Velocity) :
    action f (fun x => φ x * χ x) σ v =
      φ v * action f χ σ v + χ v * action f φ σ v +
        2 * frameBilinear (σ v) (gradient φ v) (gradient χ v) := by
  unfold action
  have hi : 1 + 1 ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr
    (show (1:ℕ∞) + 1 ≤ ⊤ from le_top)
  rw [frameLaplacian_mul (hφ.of_le hi) (hχ.of_le hi)]
  simp only [fderiv_fun_mul (hφ.differentiable (by simp) v) (hχ.differentiable (by simp) v),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,add_mul,
    mul_assoc,sum_add_distrib,← mul_sum]
  ring

def size (K : ℝ) : ℝ := 1 + K * ∫ z, fluxSingularity z

theorem size_nonneg (hK : 0 ≤ K) : 0 ≤ size K := by
  have hm : 0 ≤ ∫ z, fluxSingularity z := integral_nonneg (singular_nonneg 1)
  unfold size
  positivity

theorem Data.action_abs (h : Data n K f) (v : Velocity)
    (hσ : ∀ p, frameQuadratic (σ v) p = landauQuadratic f v p) :
    |action f (power (n+4)) σ v| ≤
      ((n:ℝ)+4) * (((n:ℝ)+8) * bracket v ^ (n+3) * size K) := by
  rw [h.action_eq v hσ,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+4)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (h.directed_integral v).2

theorem Data.trace_bound (h : Data n K f) (v : Velocity) (S : DiffusionFrame)
    (hσ : ∀ p, frameQuadratic S p = landauQuadratic f v p) :
    frameTrace S ≤ 2 * size K := by
  obtain ⟨hi,he⟩ := frameTrace_eq_integral v
    (MomentCoefficient.kernel_integrable h.K_nonneg h.integrable h.nonneg h.bounded v) S hσ
  obtain ⟨hj,hb⟩ := h.singular_bound zero_lt_one v
  rw [one_mul] at hb
  rw [he]
  refine (integral_mono hi ((h.integrable.add'' hj).const_mul 2) ?_).trans ?_
  · intro w
    dsimp only
    have hd : ‖v-w‖⁻¹ ≤ 1 + singular 1 (v-w) := by
      rcases le_total ‖v-w‖ 1 with hx | hx
      · rw [singular,Set.indicator_of_mem (by simpa using hx :
          v-w ∈ Metric.closedBall (0 : Velocity) 1),← inv_pow]
        nlinarith only [sq_nonneg (‖v-w‖⁻¹ - 1),inv_nonneg.mpr (norm_nonneg (v-w))]
      · exact (inv_le_one_of_one_le₀ hx).trans (le_add_of_nonneg_right (singular_nonneg _ _))
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd zero_le_two)
      (h.nonneg w)).trans_eq ?_
    ring
  · rw [integral_const_mul,integral_add h.integrable hj,h.mass]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) zero_le_two

theorem mixed_bound (n : ℕ) (p v : Velocity) (S : DiffusionFrame) :
    |frameBilinear S (gradient (power (n+4)) v) p| ≤
      ((n:ℝ)+4) * bracket v ^ (n+3) * ‖p‖ * frameTrace S := by
  have hv := bracket_pos v
  unfold frameBilinear frameTrace
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [gradient_inner,power_D,abs_mul,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ ((n:ℝ)+4) * bracket v ^ (n+2))]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
    (by positivity)) (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (norm_le_bracket v) (norm_nonneg _))
    (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_succ (bracket v) (n+2)]
  ring

end FengWangKac.MomentGrowth
