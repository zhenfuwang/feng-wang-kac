import FengWangKac.BarrierLandau
import FengWangKac.Initial
import FengWangKac.Flux

/-!
# Comparison against Gaussian supersolutions of the Landau equation

Multiply both sides by an exponential factor in time. Its decay rate
exceeds the linear reaction coefficient, so a positive gap yields a
strict differential inequality. Polynomial decay controls the gap at
infinity on every time cylinder.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.UpperBarrier

variable {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {P A b κ k : ℝ}

def weighted (k : ℝ) (f : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  exp (-k * t) * f t v

theorem gaussian (A b κ k t : ℝ) (v : Velocity) :
    gaussianBarrier A b (k - κ) t v = exp (-k * t) * (A * exp (κ * t) * exp (-b * ‖v‖ ^ 2)) := by
  rw [gaussianBarrier, show -b * ‖v‖ ^ 2 - (k - κ) * t =
    -k * t + (κ * t + -b * ‖v‖ ^ 2) by ring, exp_add, exp_add]
  ring

theorem time (h : IsClassicalLandauSolution f σ) (k : ℝ) {t : ℝ} (ht : 0 < t) (v : Velocity) :
    HasDerivAt (fun s => weighted k f s v)
      (exp (-k * t) * (-k) * f t v + exp (-k * t) * deriv (fun s => f s v) t) t := by
  simpa only [mul_one] using
    (((hasDerivAt_id' t).const_mul (-k)).exp.mul (h.time t ht v).hasDerivAt)

theorem residual (h : IsClassicalLandauSolution f σ) (k : ℝ) {t : ℝ} (ht : 0 < t)
    (v : Velocity) :
    deriv (fun s => weighted k f s v) t - frameLaplacian (σ t v) (weighted k f t) v =
      weighted k f t v * (8 * π * f t v - k) := by
  have hl : frameLaplacian (σ t v) (weighted k f t) v =
      exp (-k * t) * frameLaplacian (σ t v) (f t) v := by
    simp only [frameLaplacian, weighted, directionalSecond, deriv_const_mul_field', Finset.mul_sum]
  rw [(time h k ht v).deriv, hl, h.equation t ht v, weighted]
  ring

theorem bounded (hP : 0 < P) {x : ℝ} {v : Velocity}
    (hx : x ≤ P / bracket v ^ 2) : x ≤ P :=
  hx.trans (div_le_self hP.le (one_le_pow₀ (bracket_ge_one v)))

theorem tail (h : IsClassicalLandauSolution f σ)
    (hp : ∀ t, 0 ≤ t → ∀ v, f t v ≤ P / bracket v ^ 2) (hk : 0 ≤ k)
    (hA : 0 < A) (b κ : ℝ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t)
    {v : Velocity} (hv : √(P / ε) ≤ ‖v‖) :
    weighted k f t v - gaussianBarrier A b κ t v ≤ ε := by
  refine (sub_le_self _ (gaussianBarrier_pos hA _ _ _ _).le).trans ?_
  have ht' : exp (-k * t) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) ht)
  refine (mul_le_of_le_one_left (h.nonneg t ht v) ht').trans ((hp t ht v).trans ?_)
  rw [div_le_iff₀ (pow_pos (bracket_pos v) _), ← div_le_iff₀' hε]
  exact (sqrt_le_iff.mp hv).2.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket v) _)

/-- Comparison only requires the sign of the residual where the
solution would exceed the proposed Gaussian. -/
theorem comparison (h : IsClassicalLandauSolution f σ) (hP : 0 < P) (hA : 0 < A)
    (hp : ∀ t, 0 ≤ t → ∀ v, f t v ≤ P / bracket v ^ 2)
    (hinit : ∀ v, f 0 v ≤ A * exp (-b * ‖v‖ ^ 2))
    (hs : ∀ t, 0 < t → ∀ v, A * exp (κ * t) * exp (-b * ‖v‖ ^ 2) < f t v →
      4 * b ^ 2 * frameQuadratic (σ t v) v - 2 * b * frameTrace (σ t v) + 8 * π * f t v ≤ κ) :
    ∀ t, 0 ≤ t → ∀ v, f t v ≤ A * exp (κ * t) * exp (-b * ‖v‖ ^ 2) := by
  let k := 8 * π * P + 1
  have hk : 0 ≤ k := by unfold k; positivity
  have hcont : Continuous (Function.uncurry (gaussianBarrier A b (k - κ))) := by
    unfold Function.uncurry gaussianBarrier
    fun_prop
  have hwt : Continuous (fun z : ℝ × Velocity => exp (-k * z.1)) := by fun_prop
  have hw : ContinuousOn (Function.uncurry (weighted k f)) (Ici 0 ×ˢ univ) :=
    hwt.continuousOn.mul h.continuous
  suffices hc : ∀ t, 0 ≤ t → ∀ v, weighted k f t v ≤ gaussianBarrier A b (k - κ) t v by
    intro t ht v
    simpa only [gaussian, weighted, mul_le_mul_iff_right₀ (exp_pos _)] using hc t ht v
  refine parabolic_comparison σ (hw.sub hcont.continuousOn)
    (fun t ht => contDiff_const.mul (h.space t ht)) ?_
    (fun t ht v => (time h k ht v).differentiableAt)
    (fun t _ v => (gaussianBarrier_time A b (k - κ) t v).differentiableAt) ?_ ?_ ?_
  · intro t _
    unfold gaussianBarrier
    exact contDiff_const.mul ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).exp
  · simpa only [weighted, gaussian, mul_zero, exp_zero, one_mul, mul_one] using hinit
  · intro T _ ε hε
    exact ⟨√(P / ε),fun t ht v hv => tail h hp hk hA b (k - κ) hε ht.1 hv⟩
  · intro t ht v hv
    have hgap : A * exp (κ * t) * exp (-b * ‖v‖ ^ 2) < f t v := by
      simpa only [gaussian, weighted, mul_lt_mul_iff_right₀ (exp_pos _)] using hv
    have hneg : 8 * π * f t v - k < 0 := by
      unfold k
      linarith only [mul_le_mul_of_nonneg_left (bounded hP (hp t ht.le v))
        (by positivity : 0 ≤ 8 * π)]
    rw [residual h k ht v, (gaussianBarrier_time A b (k - κ) t v).deriv,
      frameLaplacian_gaussianBarrier, ← mul_sub]
    refine (mul_lt_mul_of_neg_right hv hneg).trans_le ?_
    apply mul_le_mul_of_nonneg_left _ (gaussianBarrier_pos hA _ _ _ _).le
    linarith only [hs t ht v hgap]

end FengWangKac.UpperBarrier
