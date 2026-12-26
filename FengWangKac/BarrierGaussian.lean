import FengWangKac.BarrierComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gaussian subsolutions

The two barriers of Section 2.1 differ only in the decay coefficient in
time. We compute their derivatives directly and prove the comparison
criterion against a nonnegative classical supersolution.
-/

noncomputable section

open Set Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac

/-- Both the decaying and stationary Gaussian profiles. -/
def gaussianBarrier (d b κ t : ℝ) (v : Velocity) : ℝ :=
  d * exp (-b * ‖v‖ ^ 2 - κ * t)

theorem gaussianBarrier_pos {d : ℝ} (hd : 0 < d) (b κ t : ℝ) (v : Velocity) :
    0 < gaussianBarrier d b κ t v := mul_pos hd (exp_pos _)

theorem gaussianBarrier_time (d b κ t : ℝ) (v : Velocity) :
    HasDerivAt (fun s => gaussianBarrier d b κ s v)
      (gaussianBarrier d b κ t v * (-κ)) t := by
  convert ((((hasDerivAt_id' t).const_mul κ).const_sub (-b * ‖v‖ ^ 2)).exp.const_mul d)
    using 1
  unfold gaussianBarrier
  ring

private theorem gaussianBarrier_line (d b κ t : ℝ) (v w : Velocity) (r : ℝ) :
    HasDerivAt (fun s : ℝ => gaussianBarrier d b κ t (v + s • w))
      (gaussianBarrier d b κ t (v + r • w) *
        (-2 * b * (⟪v, w⟫_ℝ + r * ‖w‖ ^ 2))) r := by
  have h := ((hasDerivAt_id' r).smul_const w).const_add v
  convert (((h.norm_sq.const_mul (-b)).sub_const (κ * t)).exp.const_mul d) using 1
  simp only [gaussianBarrier, one_smul, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  ring

theorem directionalSecond_gaussianBarrier (d b κ t : ℝ) (v w : Velocity) :
    directionalSecond (gaussianBarrier d b κ t) v w =
      gaussianBarrier d b κ t v * (4 * b ^ 2 * ⟪v, w⟫_ℝ ^ 2 - 2 * b * ‖w‖ ^ 2) := by
  have h := (gaussianBarrier_line d b κ t v w 0).mul
    ((((hasDerivAt_id' (0 : ℝ)).mul_const (‖w‖ ^ 2)).const_add ⟪v, w⟫_ℝ).const_mul (-2 * b))
  unfold directionalSecond
  rw [funext fun r => (gaussianBarrier_line d b κ t v w r).deriv]
  refine h.deriv.trans ?_
  simp only [zero_smul, add_zero, zero_mul]
  ring

theorem frameLaplacian_gaussianBarrier (σ : DiffusionFrame) (d b κ t : ℝ) (v : Velocity) :
    frameLaplacian σ (gaussianBarrier d b κ t) v =
      gaussianBarrier d b κ t v *
        (4 * b ^ 2 * frameQuadratic σ v - 2 * b * frameTrace σ) := by
  simp only [frameLaplacian, directionalSecond_gaussianBarrier, frameQuadratic, frameTrace,
    Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- A radius uniform over all nonnegative times. -/
theorem gaussianBarrier_tail {d b κ ε : ℝ} (hb : 0 < b)
    (hκ : 0 ≤ κ) (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) {v : Velocity}
    (hv : √(d / ε / b) ≤ ‖v‖) : gaussianBarrier d b κ t v ≤ ε := by
  have hsize := (div_le_iff₀' hb).mp ((Real.sqrt_le_iff.mp hv).2)
  have h : d / ε ≤ exp (b * ‖v‖ ^ 2 + κ * t) := by
    linarith only [hsize, mul_nonneg hκ ht, add_one_le_exp (b * ‖v‖ ^ 2 + κ * t)]
  rw [gaussianBarrier, neg_mul, ← neg_add', exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _)]
  exact (div_le_iff₀' hε).mp h

/-- A positive barrier cannot cross a nonnegative supersolution where
the explicit Gaussian residual is strictly negative. -/
theorem gaussianBarrier_comparison {f : ℝ → Velocity → ℝ}
    (σ : ℝ → Velocity → DiffusionFrame) {d b κ : ℝ}
    (hd : 0 < d) (hb : 0 < b) (hκ : 0 ≤ κ)
    (hc : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hf : ∀ t : ℝ, 0 < t → ContDiff ℝ (1 + 1) (f t))
    (htf : ∀ t : ℝ, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => f s v) t)
    (hpos : ∀ t : ℝ, 0 ≤ t → ∀ v, 0 ≤ f t v)
    (hinit : ∀ v, d * exp (-b * ‖v‖ ^ 2) ≤ f 0 v)
    (hsup : ∀ t : ℝ, 0 < t → ∀ v,
      frameLaplacian (σ t v) (f t) v ≤ deriv (fun s => f s v) t)
    (hstrict : ∀ t : ℝ, 0 < t → ∀ v, f t v < gaussianBarrier d b κ t v →
      -κ < 4 * b ^ 2 * frameQuadratic (σ t v) v - 2 * b * frameTrace (σ t v)) :
    ∀ T : ℝ, 0 ≤ T → ∀ v, gaussianBarrier d b κ T v ≤ f T v := by
  have hcont : Continuous (Function.uncurry (gaussianBarrier d b κ)) := by
    unfold Function.uncurry gaussianBarrier
    fun_prop
  refine parabolic_comparison σ (hcont.continuousOn.sub hc) ?_ hf
    (fun t _ v => (gaussianBarrier_time d b κ t v).differentiableAt) htf ?_ ?_ ?_
  · intro t _
    unfold gaussianBarrier
    exact contDiff_const.mul
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).exp
  · simpa only [gaussianBarrier, mul_zero, sub_zero] using hinit
  · intro T _ ε hε
    exact ⟨√(d / ε / b), fun t ht v hv =>
      (sub_le_self _ (hpos t ht.1 v)).trans (gaussianBarrier_tail hb hκ hε ht.1 hv)⟩
  · intro t ht v hlt
    rw [(gaussianBarrier_time d b κ t v).deriv, frameLaplacian_gaussianBarrier]
    exact lt_of_lt_of_le (sub_neg.mpr (mul_lt_mul_of_pos_left (hstrict t ht v hlt)
      (gaussianBarrier_pos hd b κ t v))) (sub_nonneg.mpr (hsup t ht v))

end FengWangKac
