import FengWangKac.SmoothProfileCalculus

/-!
# Convergence of the derivative at each point of differentiability

Subtract the affine approximation at the observation point before
differentiating the convolution kernel. The remainder is little-o of the
radius, canceling the inverse radius in the differentiated kernel. This
does not require the derivative to be continuous.
-/

noncomputable section
open MeasureTheory Filter Metric
open scoped ContDiff Topology

namespace FengWangKac.SmoothProfile

def derivativeMass := ∫ y, ‖fderiv ℝ kernel y‖

theorem derivativeMass_nonneg : 0 ≤ derivativeMass := integral_nonneg fun _ => norm_nonneg _

theorem derivative_integrable : Integrable (fun y => ‖fderiv ℝ kernel y‖) :=
  ((smooth.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (compact.fderiv ℝ)).norm

variable {g : Velocity → Velocity} {B : ℝ}

/-- Estimate the error against an arbitrary linear map on the whole
averaging ball. -/
theorem derivative_error (hg : Continuous g) (n : ℕ) (v : Velocity)
    (A : Velocity →L[ℝ] Velocity) (hB : 0 ≤ B)
    (hb : ∀ y : Velocity, ‖y‖ ≤ 1 →
      ‖g (v - radius n • y) - g v - A (v - radius n • y - v)‖ ≤ B * radius n) :
    ‖fderiv ℝ (average n g) v - A‖ ≤ derivativeMass * B := by
  let a := fun z => g v + A (z - v)
  have ha : ContDiff ℝ 1 a := contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))
  have hd (z) : fderiv ℝ a z = A := by
    have he := (A.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const v)).const_add (g v)
    exact he.fderiv
  have he (p) : fderiv ℝ (average n a) v p = A p := by
    rw [average_derivative ha]
    simp_rw [hd,average_const]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg derivativeMass_nonneg hB) fun p => ?_
  rw [ContinuousLinearMap.sub_apply,← he p,kernel_derivative hg,kernel_derivative ha.continuous,
    ← integral_sub (kernel_integrable hg n v _) (kernel_integrable ha.continuous n v _)]
  have hmass : (∫ y, ‖fderiv ℝ kernel y‖ * B * ‖p‖) = derivativeMass * B * ‖p‖ := by
    rw [integral_mul_const,integral_mul_const,derivativeMass]
  rw [← hmass]
  refine norm_integral_le_of_norm_le ((derivative_integrable.mul_const B).mul_const ‖p‖) ?_
  filter_upwards with y
  by_cases hy : y ∈ tsupport kernel
  · have hr := radius_pos n
    have hs := hb y (support y hy)
    rw [← sub_add_eq_sub_sub] at hs
    rw [← smul_sub,norm_smul]
    refine (mul_le_mul ((fderiv ℝ kernel y).le_opNorm _) hs (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le]
    field_simp
  · simp [fderiv_of_notMem_tsupport ℝ hy]

theorem derivative_limit (hg : Differentiable ℝ g) (v : Velocity) :
    Tendsto (fun n => fderiv ℝ (average n g) v) atTop (𝓝 (fderiv ℝ g v)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let B := ε / (derivativeMass + 1)
  have hd := derivativeMass_nonneg
  have hB : 0 < B := by unfold B; positivity
  have he : derivativeMass * B < ε := by
    unfold B
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [hε]
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hg v).hasFDerivAt).bound hB
  obtain ⟨δ,hδ,hc⟩ := Metric.eventually_nhds_iff.mp ho
  filter_upwards [radius_limit.eventually (gt_mem_nhds hδ)] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (derivative_error hg.continuous n v _ hB.le ?_) he
  intro y hy
  have hx := shift_le n v y hy
  have hm := hc (y := v - radius n • y - v) (by rw [dist_zero_right]; exact hx.trans_lt hn)
  rw [add_sub_cancel] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hx hB.le)

theorem hessian_estimate {f : Velocity → ℝ} {G H : ℝ} (h : FluxBounds f G H)
    (n : ℕ) (v : Velocity) :
    ‖fderiv ℝ (average n (logGradient f)) v‖ ≤
      derivativeMass * (5 * H) * bracket v ^ 2 := by
  have hh := h.hessian_nonneg
  rw [mul_assoc]
  have hb := derivative_error h.diff.continuous n v 0
    (by positivity : 0 ≤ 5 * H * bracket v ^ 2)
  simp only [ContinuousLinearMap.zero_apply,sub_zero] at hb
  refine hb fun y hy => (h.gradient_difference_mvt _ _).trans ?_
  refine mul_le_mul ?_ (shift_le n v y hy) (norm_nonneg _) (by positivity)
  rw [mul_comm 5 H,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    nlinarith only [pow_le_pow_left₀ (bracket_pos _).le (bracket_shift n v y hy) 2]) hh

end FengWangKac.SmoothProfile
