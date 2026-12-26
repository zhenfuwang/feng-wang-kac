import FengWangKac.UpperBarrierComparison

/-!
# Uniform Gaussian comparison from decay faster than the inverse bracket

For a polynomial envelope of order p > 1, the reaction coefficient is
small compared to the trace on the exterior of a fixed ball. This permits
a stationary Gaussian barrier even at the fractional exponent 5/4.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac

variable {p P A b c C : ℝ}

namespace MomentQuadratic
open UpperBarrier

private theorem compare {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    (h : IsClassicalLandauSolution f σ) (hP : 0 < P) (hA : 0 < A)
    (hp : ∀ t, 0 ≤ t → ∀ v, f t v ≤ P / bracket v)
    (hinit : ∀ v, f 0 v ≤ A * exp (-b * ‖v‖ ^ 2))
    (hs : ∀ t, 0 < t → ∀ v, A * exp (-b * ‖v‖ ^ 2) < f t v →
      4 * b ^ 2 * frameQuadratic (σ t v) v - 2 * b * frameTrace (σ t v) + 8 * π * f t v ≤ 0) :
    ∀ t, 0 ≤ t → ∀ v, f t v ≤ A * exp (-b * ‖v‖ ^ 2) := by
  let k := 8 * π * P + 1
  have hk : 0 ≤ k := by unfold k; positivity
  have he (t : ℝ) (v : Velocity) :
      gaussianBarrier A b k t v = exp (-k * t) * (A * exp (-b * ‖v‖ ^ 2)) := by
    simpa only [sub_zero,zero_mul,exp_zero,mul_one] using gaussian A b 0 k t v
  have hcont : Continuous (Function.uncurry (gaussianBarrier A b k)) := by
    unfold Function.uncurry gaussianBarrier
    fun_prop
  have hwt : Continuous (fun z : ℝ × Velocity => exp (-k * z.1)) := by fun_prop
  have hw : ContinuousOn (Function.uncurry (weighted k f)) (Ici 0 ×ˢ univ) :=
    hwt.continuousOn.mul h.continuous
  suffices hc : ∀ t, 0 ≤ t → ∀ v, weighted k f t v ≤ gaussianBarrier A b k t v by
    intro t ht v
    simpa only [he, weighted, mul_le_mul_iff_right₀ (exp_pos _)] using hc t ht v
  refine parabolic_comparison σ (hw.sub hcont.continuousOn)
    (fun t ht => contDiff_const.mul (h.space t ht)) ?_
    (fun t ht v => (time h k ht v).differentiableAt)
    (fun t _ v => (gaussianBarrier_time A b k t v).differentiableAt) ?_ ?_ ?_
  · intro t _
    unfold gaussianBarrier
    exact contDiff_const.mul ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).exp
  · simpa only [weighted,he,mul_zero,exp_zero,one_mul] using hinit
  · intro T _ ε hε
    refine ⟨P / ε,fun t ht v hv => ?_⟩
    have ht' : exp (-k * t) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) ht.1)
    refine (sub_le_self _ (gaussianBarrier_pos hA _ _ _ _).le).trans ?_
    refine (mul_le_of_le_one_left (h.nonneg t ht.1 v) ht').trans ((hp t ht.1 v).trans ?_)
    rw [div_le_iff₀ (bracket_pos v), ← div_le_iff₀' hε]
    exact hv.trans (norm_le_bracket v)
  · intro t ht v hv
    have hgap : A * exp (-b * ‖v‖ ^ 2) < f t v := by
      simpa only [he,weighted,mul_lt_mul_iff_right₀ (exp_pos _)] using hv
    have hneg : 8 * π * f t v - k < 0 := by
      unfold k
      linarith only [mul_le_mul_of_nonneg_left
        ((hp t ht.le v).trans (div_le_self hP.le (bracket_ge_one v))) (by positivity : 0 ≤ 8 * π)]
    rw [residual h k ht v, (gaussianBarrier_time A b k t v).deriv,
      frameLaplacian_gaussianBarrier, ← mul_sub]
    refine (mul_lt_mul_of_neg_right hv hneg).trans_le ?_
    apply mul_le_mul_of_nonneg_left _ (gaussianBarrier_pos hA _ _ _ _).le
    linarith only [hs t ht v hgap]

private theorem exterior {S : DiffusionFrame} {x : ℝ} {v : Velocity}
    (hp : 1 < p) (hP : 0 < P) (hb : 0 < b) (hc : 0 < c)
    (hsmall : 4 * b * C ≤ c) (hx : x ≤ P / bracket v ^ p)
    (htr : c / bracket v ≤ frameTrace S) (hq : frameQuadratic S v ≤ C / bracket v)
    (hv : (8 * π * P / (b * c)) ^ (p - 1)⁻¹ ≤ bracket v) :
    4 * b ^ 2 * frameQuadratic S v - 2 * b * frameTrace S + 8 * π * x ≤ 0 := by
  have hr := bracket_pos v
  have hs := sub_pos.mpr hp
  have ht := Real.rpow_le_rpow (by positivity) hv hs.le
  rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ hs.ne',Real.rpow_one] at ht
  have he : 8 * π * x * bracket v ≤ b * c := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hr (p - 1))
    have hy := (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).mp hx
    refine le_trans ?_ ((div_le_iff₀' (mul_pos hb hc)).mp ht)
    have hpow : bracket v * bracket v ^ (p - 1) = bracket v ^ p := by
      rw [Real.rpow_sub hr, Real.rpow_one]
      field_simp
    rw [mul_assoc, hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  apply le_of_mul_le_mul_right _ hr
  linarith only [he, mul_le_mul_of_nonneg_left hsmall hb.le,
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mp hq) (by positivity : 0 ≤ 4 * b ^ 2),
    mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp htr) (by positivity : 0 ≤ 2 * b)]

end MomentQuadratic

/-- A polynomial tail of any order strictly above one suffices. -/
theorem gaussian_upper_of_superlinear_basic {L : ℝ} (h₀ : 0 < L) (hp : 1 < p) (hP : 0 < P)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ A > (0 : ℝ), ∃ α > (0 : ℝ), ∀ u σ,
      (∀ v, u 0 v ≤ L * exp (-‖v‖ ^ 2 / L)) →
      IsClassicalLandauSolution u σ →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ P / bracket v ^ p) →
      (∀ t, 0 < t → ∀ v, c / bracket v ≤ frameTrace (σ t v)) →
      (∀ t, 0 < t → ∀ v, frameQuadratic (σ t v) v ≤ C / bracket v) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ A * exp (-α * ‖v‖ ^ 2) := by
  let α := min (1 / L) (c / (4 * C))
  have hα : 0 < α := by unfold α; positivity
  have hsmall : 4 * α * C ≤ c := by
    rw [mul_comm 4, mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < 4 * C)).mp (min_le_right _ _)
  let R := (8 * π * P / (α * c)) ^ (p - 1)⁻¹
  let A := max L (P * exp (α * R ^ 2))
  have hA : 0 < A := h₀.trans_le (le_max_left _ _)
  refine ⟨A,hA,α,hα,?_⟩
  intro u σ hi h hu htr hq
  have hu' (t : ℝ) (ht : 0 ≤ t) (v : Velocity) : u t v ≤ P / bracket v := by
    refine (hu t ht v).trans (div_le_div_of_nonneg_left hP.le (bracket_pos v) ?_)
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le (bracket_ge_one v) hp.le)
  refine MomentQuadratic.compare h hP hA hu' ?_ ?_
  · intro v
    refine (hi v).trans (mul_le_mul (le_max_left _ _) (exp_le_exp.mpr ?_)
      (exp_pos _).le hA.le)
    rw [show -‖v‖ ^ 2 / L = -(1 / L) * ‖v‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)
  intro t ht v hv
  refine MomentQuadratic.exterior hp hP hα hc hsmall (hu t ht.le v) (htr t ht v) (hq t ht v) ?_
  by_contra! hR
  have hvr : ‖v‖ ≤ R := (norm_le_bracket v).trans hR.le
  have hb : P ≤ A * exp (-α * ‖v‖ ^ 2) := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvr 2) hα.le)) hP.le).trans
        (le_max_right _ _)
  exact (not_lt.mpr (((hu' t ht.le v).trans (div_le_self hP.le (bracket_ge_one v))).trans hb)) hv

theorem gaussian_upper_of_superlinear (a : InitialBounds) (hp : 1 < p) (hP : 0 < P)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ A > (0 : ℝ), ∃ α > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ P / bracket v ^ p) →
      (∀ t, 0 < t → ∀ v, c / bracket v ≤ frameTrace (σ t v)) →
      (∀ t, 0 < t → ∀ v, frameQuadratic (σ t v) v ≤ C / bracket v) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ A * exp (-α * ‖v‖ ^ 2) := by
  obtain ⟨A,hA,α,hα,h⟩ := gaussian_upper_of_superlinear_basic a.gaussian_pos hp hP hC hc
  exact ⟨A,hA,α,hα,fun u σ hi => h u σ hi.gaussian⟩

end FengWangKac
