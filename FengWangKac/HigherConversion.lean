import FengWangKac.HigherScoreBasis

/-!
# Conversion between the normalized Hessian and the logarithmic Hessian

The normalized Hessian is the sum of the logarithmic Hessian and the
outer product of the logarithmic gradient with itself. The conversion
uses only differentiability of the logarithm and its gradient, so it
applies to the initial slice under Assumption 1.2.
-/

noncomputable section
open Real InnerProductSpace Set
open scoped InnerProductSpace ContDiff

namespace FengWangKac
namespace Higher
open Finset

variable {f : Velocity → ℝ} {v : Velocity} {G H I : ℝ}

private def outer (p : Velocity) : Velocity →L[ℝ] Velocity :=
  (toDual ℝ Velocity p).smulRight p

private theorem norm_outer (p : Velocity) : ‖outer p‖ = ‖p‖ ^ 2 := by
  rw [outer, ContinuousLinearMap.norm_smulRight_apply, LinearIsometryEquiv.norm_map, sq]

/-- A representation of the normalized Hessian square which makes sense
without continuity of the second derivative. -/
theorem ratio_log_formula (hp : ∀ x, 0 < f x) (hd : Differentiable ℝ (logDensity f))
    (hg : Differentiable ℝ (logGradient f)) (v : Velocity) :
    hessianRatio f v =
      ∑ i, ‖logHessian f v (basis i) + ⟪logGradient f v,basis i⟫_ℝ • logGradient f v‖ ^ 2 := by
  have hf : Differentiable ℝ f := by
    simpa only [logDensity, exp_log (hp _)] using hd.exp
  simp only [ratio_eq, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← basis_squares]
  simp only [hessianEntry_eq hf hp hg, scoreEntry_gradient hg, scoreEntry,
    inner_add_left, real_inner_smul_left, add_comm]

private theorem ratio_outer (hp : ∀ x, 0 < f x) (hd : Differentiable ℝ (logDensity f))
    (hg : Differentiable ℝ (logGradient f)) (v : Velocity) :
    hessianRatio f v =
      ∑ i, ‖(logHessian f v + outer (logGradient f v)) (basis i)‖ ^ 2 :=
  ratio_log_formula hp hd hg v

/-- The Hilbert-Schmidt norm bounds the operator norm with constant one. -/
private theorem opNorm_le_columns (A : Velocity →L[ℝ] Velocity) :
    ‖A‖ ≤ √(∑ i, ‖A (basis i)‖ ^ 2) := by
  refine A.opNorm_le_bound (sqrt_nonneg _) fun x => ?_
  have he : (∑ i, ⟪x,basis i⟫_ℝ • basis i) = x := by
    simpa only [basis, EuclideanSpace.basisFun_apply, real_inner_comm _ x] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' x
  have hx := congrArg A he
  simp only [map_sum, map_smul] at hx
  rw [← hx]
  apply (norm_sum_le _ _).trans
  simp only [norm_smul, Real.norm_eq_abs]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => |⟪x,basis i⟫_ℝ|) (fun i => ‖A (basis i)‖)
  simp only [sq_abs, basis_squares] at h
  rw [← Real.sqrt_sq (show 0 ≤ ∑ i, |⟪x,basis i⟫_ℝ| * ‖A (basis i)‖ from
    sum_nonneg fun _ _ => by positivity)]
  apply (sqrt_le_sqrt h).trans_eq
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm]

theorem ratio_bound_of_logHessian (hp : ∀ x, 0 < f x) (hd : Differentiable ℝ (logDensity f))
    (hg : Differentiable ℝ (logGradient f)) (hG : ‖logGradient f v‖ ≤ G * bracket v)
    (hH : ‖logHessian f v‖ ≤ H * bracket v ^ 2) :
    hessianRatio f v / bracket v ^ 4 ≤ 3 * (H + G ^ 2) ^ 2 := by
  let A := logHessian f v + outer (logGradient f v)
  have hA : ‖A‖ ≤ (H + G ^ 2) * bracket v ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_outer]
    apply (add_le_add hH (pow_le_pow_left₀ (norm_nonneg _) hG 2)).trans_eq
    ring
  have hv := bracket_pos v
  rw [div_le_iff₀ (by positivity), ratio_outer hp hd hg]
  calc
    _ ≤ ∑ _ : Fin 3, ((H + G ^ 2) * bracket v ^ 2) ^ 2 := by
      refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      exact (A.le_opNorm (basis i)).trans (by rw [norm_basis, mul_one]; exact hA)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num only [Nat.cast_ofNat]
      ring

/-- Recover the logarithmic Hessian with no extra dimensional constant. -/
theorem logHessian_bound_of_ratio (hp : ∀ x, 0 < f x) (hd : Differentiable ℝ (logDensity f))
    (hg : Differentiable ℝ (logGradient f)) (hG : ‖logGradient f v‖ ≤ G * bracket v)
    (hI : hessianRatio f v / bracket v ^ 4 ≤ I) :
    ‖logHessian f v‖ ≤ (√I + G ^ 2) * bracket v ^ 2 := by
  have hv := bracket_pos v
  rw [div_le_iff₀ (by positivity), ratio_outer hp hd hg] at hI
  have hA := (opNorm_le_columns _).trans (sqrt_le_sqrt hI)
  have h := norm_sub_le (logHessian f v + outer (logGradient f v)) (outer (logGradient f v))
  rw [add_sub_cancel_right, norm_outer] at h
  refine h.trans ((add_le_add hA (pow_le_pow_left₀ (norm_nonneg _) hG 2)).trans_eq ?_)
  rw [show bracket v ^ 4 = (bracket v ^ 2) ^ 2 by ring, Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _)]
  ring

end Higher

/-- A uniform initial value for the weighted order-two estimate. -/
theorem InitialDensity.hessianRatio_bound {a : InitialBounds} {f : Velocity → ℝ}
    (h : InitialDensity a f) (v : Velocity) :
    hessianRatio f v / bracket v ^ 4 ≤ 3 * (a.L₂ + a.L₁ ^ 2) ^ 2 :=
  Higher.ratio_bound_of_logHessian h.pos h.log_diff h.gradient_diff
    (h.gradient_bound v) (h.hessian_bound v)

/-- Joint continuity through time zero follows from that of the score
and its spatial differential. No time derivative at zero is needed. -/
theorem continuousOn_hessianRatio {u : ℝ → Velocity → ℝ}
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v)
    (hd : ∀ t, 0 ≤ t → Differentiable ℝ (logDensity (u t)))
    (hg : ∀ t, 0 ≤ t → Differentiable ℝ (logGradient (u t)))
    (h₁ : ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ))
    (h₂ : ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × Velocity => hessianRatio (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  have hc : ContinuousOn (fun z : ℝ × Velocity =>
      ∑ i, ‖logHessian (u z.1) z.2 (Higher.basis i) +
        ⟪logGradient (u z.1) z.2,Higher.basis i⟫_ℝ • logGradient (u z.1) z.2‖ ^ 2)
      (Ici 0 ×ˢ univ) := by
    refine continuousOn_finset_sum _ fun i _ => ?_
    exact ((h₂.clm_apply continuousOn_const).add
      ((h₁.inner (𝕜 := ℝ) continuousOn_const).smul h₁)).norm.pow 2
  exact hc.congr fun z hz =>
    Higher.ratio_log_formula (hp z.1 hz.1) (hd z.1 hz.1) (hg z.1 hz.1) z.2

/-- The continuity criterion with the assumptions separated at time zero
and at strictly positive times. -/
theorem InitialDensity.continuousOn_hessianRatio {a : InitialBounds}
    {u : ℝ → Velocity → ℝ} (h : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (h₁ : ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ))
    (h₂ : ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × Velocity => hessianRatio (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  have hlog (t) (ht : 0 < t) : ContDiff ℝ ∞ (logDensity (u t)) :=
    (Bernstein.smooth_space hs ht).log fun v => (hp t ht v).ne'
  refine FengWangKac.continuousOn_hessianRatio ?_ ?_ ?_ h₁ h₂
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · exact h.pos
    · exact hp t ht
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · exact h.log_diff
    · exact (hlog t ht).differentiable (by simp)
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · exact h.gradient_diff
    · exact (Bernstein.smooth_gradient (hlog t ht)).differentiable (by simp)

end FengWangKac
