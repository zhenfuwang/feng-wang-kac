import FengWangKac.MomentDifferential

/-!
# Absorption for the absolute gradient

Diagonalizing the frozen Hessian allows each coefficient derivative
to be estimated separately. One copy of the Hessian dissipation
remains for the derivative of the spatial cutoff.
-/

noncomputable section
open Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Moment
open Bernstein

variable {C c K : ℝ} {f : Velocity → ℝ}

structure Coefficients (f : Velocity → ℝ) (C c : ℝ) : Prop where
  diff : ∀ p, Differentiable ℝ (fun x => landauQuadratic f x p)
  lower : ∀ v p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ landauQuadratic f v p
  upper : ∀ v p, landauQuadratic f v p ≤ C * ‖p‖ ^ 2
  derivative : ∀ v p, ‖fderiv ℝ (fun x => landauQuadratic f x p) v‖ ≤ C * ‖p‖ ^ 2

private theorem absorb_scalar {X D r μ y : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hX : c / r ≤ X) (hD : |D| ≤ C * y) :
    -(μ ^ 2 * X) + 2 * (μ * D) ≤ C ^ 2 / c * r * y ^ 2 := by
  have hμ : μ * D ≤ |μ| * (C * y) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hD (abs_nonneg _)
  have hsq := sq_nonneg (c * |μ| - r * (C * y))
  rw [sub_sq,mul_pow,sq_abs] at hsq
  apply le_of_mul_le_mul_right _ (mul_pos hc hr)
  rw [show C ^ 2 / c * r * y ^ 2 * (c * r) = C ^ 2 * r ^ 2 * y ^ 2 by field_simp]
  linarith only [hsq,mul_le_mul_of_nonneg_left hμ (mul_pos hc hr).le,
    mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp hX) (by positivity : 0 ≤ c * μ ^ 2)]

theorem absorb (h : Coefficients f C c) (hc : 0 < c)
    (H : Velocity →L[ℝ] Velocity) (hH : ∀ x y, ⟪H x, y⟫_ℝ = ⟪H y, x⟫_ℝ)
    (σ : Velocity → DiffusionFrame) (hσ : ∀ x q, frameQuadratic (σ x) q = landauQuadratic f x q)
    (v p : Velocity) :
    -(∑ i, ‖H (σ v i)‖ ^ 2) + 2 * fderiv ℝ (fun x => frameHessian (σ x) H) v p ≤
      3 * (C ^ 2 / c * bracket v ^ 3 * ‖p‖ ^ 2) := by
  obtain ⟨e, μ, hs⟩ := frameHessian_spectral hH
  have hd : HasFDerivAt (fun x => frameHessian (σ x) H)
      (∑ i, μ i • fderiv ℝ (fun x => landauQuadratic f x (e i)) v) v := by
    simp_rw [fun x => (hs (σ x)).1, hσ]
    exact HasFDerivAt.fun_sum fun i _ => ((h.diff (e i) v).hasFDerivAt.const_mul (μ i))
  rw [hd.fderiv, (hs (σ v)).2]
  simp only [hσ, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _ : Fin 3, C ^ 2 / c * bracket v ^ 3 * ‖p‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => absorb_scalar hc (pow_pos (bracket_pos v) 3) ?_ ?_
      · simpa only [e.orthonormal.1 i, one_pow, mul_one] using h.lower v (e i)
      · rw [← Real.norm_eq_abs]
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_
          (norm_nonneg p))
        simpa only [e.orthonormal.1 i, one_pow, mul_one] using h.derivative v (e i)
    _ = _ := by simp

end FengWangKac.Moment
