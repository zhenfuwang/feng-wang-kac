import FengWangKac.HigherConversion

/-!
# Two norms for the logarithmic Hessian

The Frobenius norm here is the square root of the sum of squares of
all nine ordered second partials, including both mixed entries. The
comparison with the operator norm uses the sharp dimension factor √3.
Differentiability of the logarithmic gradient suffices at each point,
including on the initial slice.
-/

noncomputable section
open Real Finset MeasureTheory
open scoped InnerProductSpace

namespace FengWangKac
open Bernstein Higher

variable {f : Velocity → ℝ} {v : Velocity} {a : InitialBounds}

theorem logHessian_columns (hd : DifferentiableAt ℝ (logGradient f) v) :
    hessianSquare (logDensity f) v = ∑ i, ‖logHessian f v (basis i)‖ ^ 2 := by
  have he (p q : Velocity) :
      ⟪logHessian f v p,q⟫_ℝ = D p (D q (logDensity f)) v := by
    unfold logGradient at hd
    simpa only [gradient_inner] using (D_inner_const hd p q).symm
  unfold hessianSquare
  refine sum_congr rfl fun i _ => ?_
  rw [← basis_squares]
  simp only [secondPartial,he]

theorem logHessian_norm_le_frobenius (hd : DifferentiableAt ℝ (logGradient f) v) :
    ‖logHessian f v‖ ≤ √(hessianSquare (logDensity f) v) := by
  rw [logHessian_columns hd]
  let A := logHessian f v
  refine A.opNorm_le_bound (sqrt_nonneg _) fun x => ?_
  have he : (∑ i, ⟪x,basis i⟫_ℝ • basis i) = x := by
    simpa only [basis, EuclideanSpace.basisFun_apply, real_inner_comm _ x] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' x
  have hx := congrArg A he
  simp only [map_sum, map_smul] at hx
  rw [← hx]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => |⟪x,basis i⟫_ℝ|) (fun i => ‖A (basis i)‖)
  simp only [sq_abs, basis_squares] at h
  rw [← Real.sqrt_sq (show 0 ≤ ∑ i, |⟪x,basis i⟫_ℝ| * ‖A (basis i)‖ from
    sum_nonneg fun _ _ => by positivity)]
  refine (sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm]

theorem logHessian_frobenius_le_norm (hd : DifferentiableAt ℝ (logGradient f) v) :
    √(hessianSquare (logDensity f) v) ≤ √3 * ‖logHessian f v‖ := by
  rw [logHessian_columns hd]
  have h (i : Fin 3) : ‖logHessian f v (basis i)‖ ≤ ‖logHessian f v‖ := by
    simpa only [norm_basis,mul_one] using (logHessian f v).le_opNorm (basis i)
  refine (sqrt_le_sqrt (sum_le_sum (s := univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  norm_num

/-- Assumption 1.2 with the Frobenius estimate at order two implies
the operator-norm version with the same five parameters. -/
theorem InitialDensity.of_frobenius
    (hc : Continuous f) (hn : ∀ v, 0 ≤ f v) (hm : (∫ v, f v) = 1)
    (hpi : Integrable (fun v => f v • v)) (hp : (∫ v, f v • v) = 0)
    (he : (∫ v, ‖v‖ ^ 2 * f v) = 3)
    (hHi : Integrable (fun v => f v * log (f v)))
    (hH : (∫ v, f v * log (f v)) = a.H₀)
    (hIi : Integrable (fun v => ‖logGradient f v‖ ^ 2 * f v))
    (hI : (∫ v, ‖logGradient f v‖ ^ 2 * f v) = a.I₀)
    (hu : ∀ v, f v ≤ a.L₀ * exp (-‖v‖ ^ 2 / a.L₀))
    (hd : Differentiable ℝ (logDensity f)) (hg : Differentiable ℝ (logGradient f))
    (hG : ∀ v, ‖logGradient f v‖ ≤ a.L₁ * bracket v)
    (hB : ∀ v, √(hessianSquare (logDensity f) v) ≤ a.L₂ * bracket v ^ 2) :
    InitialDensity a f :=
  ⟨hc,hn,hm,hpi,hp,he,hHi,hH,hIi,hI,hu,hd,hg,hG,
    fun v => (logHessian_norm_le_frobenius (hg v)).trans (hB v)⟩

theorem InitialDensity.hessian_frobenius (hi : InitialDensity a f) (v : Velocity) :
    √(hessianSquare (logDensity f) v) ≤ (√3 * a.L₂) * bracket v ^ 2 := by
  rw [mul_assoc]
  exact (logHessian_frobenius_le_norm (hi.gradient_diff v)).trans
    (mul_le_mul_of_nonneg_left (hi.hessian_bound v) (sqrt_nonneg _))

end FengWangKac
