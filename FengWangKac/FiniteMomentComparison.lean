import FengWangKac.UpperBarrierComparison
import FengWangKac.BernsteinCutoffRadial

/-!
# Gaussian comparison for bounded classical solutions

A positive multiple of the squared bracket forces a compact maximum
for the time-weighted gap. The exponential rate in the time weight
absorbs the Laplacian of this penalty. We can then send its coefficient
to zero without any pointwise condition at spatial infinity.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.FiniteMoment
open UpperBarrier

private def penalty (ε : ℝ) (v : Velocity) := ε * (1 + ‖v‖ ^ 2)

private theorem penalty_smooth (ε : ℝ) : ContDiff ℝ (1 + 1) (penalty ε) :=
  contDiff_const.mul (contDiff_const.add (contDiff_norm_sq ℝ))

private theorem penalty_laplacian (S : DiffusionFrame) (ε : ℝ) (v : Velocity) :
    frameLaplacian S (penalty ε) v = 2 * ε * frameTrace S := by
  let g (x : ℝ) := ε * (1 + x)
  have hc : ContDiff ℝ (1 + 1) g := contDiff_const.mul (contDiff_const.add contDiff_id)
  have hd : deriv g = fun _ => ε := by
    funext x
    simpa only [mul_one] using (((hasDerivAt_id' x).const_add 1).const_mul ε).deriv
  have he : penalty ε = radialProfile g 1 := by
    funext x
    simp only [penalty,radialProfile,g,one_mul]
  rw [he,frameLaplacian_radialProfile hc,hd]
  simp [mul_comm]

private theorem laplacian_add {g u : Velocity → ℝ} (hg : ContDiff ℝ (1 + 1) g)
    (hu : ContDiff ℝ (1 + 1) u) (S : DiffusionFrame) (v : Velocity) :
    frameLaplacian S (fun x => g x + u x) v = frameLaplacian S g v + frameLaplacian S u v := by
  unfold frameLaplacian
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let γ (s : ℝ) := v + s • S i
  have hc : ContDiff ℝ (1 + 1) γ := by unfold γ; fun_prop
  have dg := (hg.comp hc).differentiable (by simp)
  have du := (hu.comp hc).differentiable (by simp)
  have dg' := (hg.comp hc).deriv'.differentiable le_rfl
  have du' := (hu.comp hc).deriv'.differentiable le_rfl
  have he : deriv ((g ∘ γ) + (u ∘ γ)) = deriv (g ∘ γ) + deriv (u ∘ γ) :=
    funext fun x => deriv_add (dg x) (du x)
  change deriv (deriv ((g ∘ γ) + (u ∘ γ))) 0 = _
  rw [he,deriv_add (dg' 0) (du' 0)]
  rfl

private theorem gaussian_smooth (A b k t : ℝ) :
    ContDiff ℝ (1 + 1) (gaussianBarrier A b k t) :=
  contDiff_const.mul ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).exp

private def perturbed (A b k ε t : ℝ) (v : Velocity) :=
  gaussianBarrier A b k t v + penalty ε v

private theorem perturbed_residual (A b k ε t : ℝ) (v : Velocity) (S : DiffusionFrame) :
    deriv (fun s => perturbed A b k ε s v) t - frameLaplacian S (perturbed A b k ε t) v =
      gaussianBarrier A b k t v * (-k - (4 * b ^ 2 * frameQuadratic S v - 2 * b * frameTrace S)) -
        2 * ε * frameTrace S := by
  unfold perturbed
  rw [deriv_add_const,(gaussianBarrier_time A b k t v).deriv,
    laplacian_add (gaussian_smooth A b k t) (penalty_smooth ε),
    frameLaplacian_gaussianBarrier,penalty_laplacian]
  ring

variable {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {K C A b r k ε : ℝ}

private theorem tail_bound (h : IsClassicalLandauSolution f σ)
    (hb : ∀ t, 0 ≤ t → ∀ v, f t v ≤ K) (hk : 0 ≤ k) (hA : 0 < A)
    (b r : ℝ) (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t)
    {v : Velocity} (hv : √(K / ε) ≤ ‖v‖) :
    weighted k f t v ≤ perturbed A b r ε t v := by
  have hw : exp (-k * t) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) ht)
  have hsize : K ≤ ε * ‖v‖ ^ 2 := (div_le_iff₀' hε).mp (sqrt_le_iff.mp hv).2
  refine (mul_le_of_le_one_left (h.nonneg t ht v) hw).trans ((hb t ht v).trans ?_)
  refine le_add_of_nonneg_of_le (gaussianBarrier_pos hA _ _ _ _).le (hsize.trans ?_)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hε.le

private theorem residual_comparison (h : IsClassicalLandauSolution f σ)
    (hb : ∀ t, 0 ≤ t → ∀ v, f t v ≤ K) (hA : 0 < A) (hε : 0 < ε)
    {t : ℝ} (ht : 0 < t) (v : Velocity)
    (hk : 8 * π * K + 2 * frameTrace (σ t v) < k)
    (hr : 4 * b ^ 2 * frameQuadratic (σ t v) v - 2 * b * frameTrace (σ t v) + 8 * π * K ≤ r)
    (hv : perturbed A b (k-r) ε t v < weighted k f t v) :
    deriv (fun s => weighted k f s v) t - frameLaplacian (σ t v) (weighted k f t) v <
      deriv (fun s => perturbed A b (k-r) ε s v) t -
        frameLaplacian (σ t v) (perturbed A b (k-r) ε t) v := by
  have htr : 0 ≤ frameTrace (σ t v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hreact := mul_le_mul_of_nonneg_left (hb t ht.le v) (by positivity : 0 ≤ 8 * π)
  have hneg : 8 * π * f t v - k < 0 := by linarith only [hk,htr,hreact]
  have hg : 8 * π * f t v - k ≤
      -(k-r) - (4 * b ^ 2 * frameQuadratic (σ t v) v - 2 * b * frameTrace (σ t v)) := by
    linarith only [hr,hreact]
  have hp : penalty ε v * (8 * π * f t v - k) ≤ -(2 * ε * frameTrace (σ t v)) := by
    have hε' : ε ≤ penalty ε v :=
      le_mul_of_one_le_right hε.le (le_add_of_nonneg_right (sq_nonneg _))
    refine (mul_le_mul_of_nonpos_right hε' hneg.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left
      (show 8 * π * f t v - k ≤ -(2 * frameTrace (σ t v)) by linarith) hε.le]
  rw [residual h k ht v,perturbed_residual]
  refine (mul_lt_mul_of_neg_right hv hneg).trans_le ?_
  rw [perturbed,add_mul,sub_eq_add_neg _ (2 * ε * _)]
  exact add_le_add (mul_le_mul_of_nonneg_left hg (gaussianBarrier_pos hA _ _ _ _).le) hp

private theorem comparison_with_penalty (h : IsClassicalLandauSolution f σ)
    (hb : ∀ t, 0 ≤ t → ∀ v, f t v ≤ K) (hA : 0 < A) (hε : 0 < ε)
    (hinit : ∀ v, f 0 v ≤ A * exp (-b * ‖v‖ ^ 2)) (hk : 0 ≤ k)
    (htr : ∀ t, 0 < t → ∀ v, 8 * π * K + 2 * frameTrace (σ t v) < k)
    (hr : ∀ t, 0 < t → ∀ v,
      4 * b ^ 2 * frameQuadratic (σ t v) v - 2 * b * frameTrace (σ t v) + 8 * π * K ≤ r) :
    ∀ t, 0 ≤ t → ∀ v, weighted k f t v ≤ perturbed A b (k-r) ε t v := by
  have hc : Continuous (Function.uncurry (perturbed A b (k-r) ε)) := by
    unfold Function.uncurry perturbed gaussianBarrier penalty
    fun_prop
  have hwt : Continuous (fun z : ℝ × Velocity => exp (-k * z.1)) := by fun_prop
  have hw : ContinuousOn (Function.uncurry (weighted k f)) (Ici 0 ×ˢ univ) :=
    hwt.continuousOn.mul h.continuous
  refine parabolic_comparison σ (hw.sub hc.continuousOn)
    (fun t ht => contDiff_const.mul (h.space t ht))
    (fun t _ => (gaussian_smooth _ _ _ _).add (penalty_smooth ε))
    (fun t ht v => (time h k ht v).differentiableAt)
    (fun t _ v => ((gaussianBarrier_time A b (k-r) t v).add_const (penalty ε v)).differentiableAt)
    ?_ ?_ ?_
  · intro v
    simp only [weighted,perturbed,gaussianBarrier,mul_zero,exp_zero,one_mul,sub_zero]
    exact (hinit v).trans (le_add_of_nonneg_right (by unfold penalty; positivity))
  · intro T _ δ hδ
    exact ⟨√(K / ε),fun t ht v hv => (sub_nonpos.mpr (tail_bound h hb hk hA b (k-r) hε
      ht.1 hv)).trans hδ.le⟩
  · intro t ht v hv
    exact residual_comparison h hb hA hε ht v (htr t ht v) (hr t ht v) hv

/-- Uniform bounds on the trace and radial quadratic form suffice for
Gaussian comparison on every finite horizon. -/
theorem comparison (h : IsClassicalLandauSolution f σ)
    (hK : 0 < K) (hC : 0 < C) (hA : 0 < A) (hb : 0 < b)
    (hu : ∀ t, 0 ≤ t → ∀ v, f t v ≤ K)
    (hinit : ∀ v, f 0 v ≤ A * exp (-b * ‖v‖ ^ 2))
    (hc : ∀ t, 0 < t → ∀ v, frameQuadratic (σ t v) v ≤ C ∧ frameTrace (σ t v) ≤ 3 * C) :
    ∀ t, 0 ≤ t → ∀ v,
      f t v ≤ A * exp ((4 * b ^ 2 * C + 8 * π * K) * t) * exp (-b * ‖v‖ ^ 2) := by
  let k := 8 * π * K + 6 * C + 1
  let r := 4 * b ^ 2 * C + 8 * π * K
  have hk : 0 ≤ k := by unfold k; positivity
  have htr (t : ℝ) (ht : 0 < t) (v : Velocity) : 8 * π * K + 2 * frameTrace (σ t v) < k := by
    unfold k
    linarith only [(hc t ht v).2]
  have hr (t : ℝ) (ht : 0 < t) (v : Velocity) :
      4 * b ^ 2 * frameQuadratic (σ t v) v - 2 * b * frameTrace (σ t v) + 8 * π * K ≤ r := by
    have ht' : 0 ≤ frameTrace (σ t v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold r
    linarith only [mul_le_mul_of_nonneg_left (hc t ht v).1 (by positivity : 0 ≤ 4 * b ^ 2),
      mul_nonneg (mul_pos zero_lt_two hb).le ht']
  intro t ht v
  suffices he : weighted k f t v ≤ gaussianBarrier A b (k-r) t v by
    simpa only [weighted,gaussian,mul_le_mul_iff_right₀ (exp_pos _)] using he
  by_contra! hgap
  let d := weighted k f t v - gaussianBarrier A b (k-r) t v
  have hd : 0 < d := sub_pos.mpr hgap
  let ε := d / (2 * (1 + ‖v‖ ^ 2))
  have hε : 0 < ε := by unfold ε; positivity
  have he := comparison_with_penalty h hu hA hε hinit hk htr hr t ht v
  have hp : penalty ε v = d / 2 := by
    unfold penalty ε
    field_simp
  rw [perturbed,hp] at he
  unfold d at he hd
  linarith only [he,hd]

end FengWangKac.FiniteMoment
