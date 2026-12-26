import FengWangKac.LandauDerivativeAnisotropic

/-!
# Hessian absorption for the Bernstein differential inequality

In an orthonormal eigenbasis of the logarithmic Hessian, the derivative
and trace terms can be paired direction by direction. The directional
estimate has one factor of the anisotropic weight, while the lower bound
has two. Completing the square therefore leaves only the dissipation of
the logarithmic gradient.
-/

noncomputable section

open Real
open scoped InnerProductSpace

namespace FengWangKac.LandauAnisotropicBounds

variable {f : Velocity → ℝ} {C c : ℝ}

theorem isotropic_lower (h : LandauAnisotropicBounds f C c) (v p : Velocity) :
    c * ‖p‖ ^ 2 / bracket v ^ 3 ≤ landauQuadratic f v p := by
  have hc := h.lower_pos
  have hv := bracket_pos v
  apply le_trans _ (h.lower v p)
  gcongr
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem quadratic_nonneg (h : LandauAnisotropicBounds f C c) (v p : Velocity) :
    0 ≤ landauQuadratic f v p := by
  have hc := h.lower_pos
  have hv := bracket_pos v
  exact le_trans (by positivity) (h.isotropic_lower v p)

theorem scale_lower (h : LandauAnisotropicBounds f C c) (v e : Velocity) :
    c * landauScale v e ^ 2 ≤ 8 * (landauQuadratic f v e * bracket v ^ 3) := by
  have hv := bracket_pos v
  have he := (div_le_iff₀ (by positivity)).mp (h.lower v e)
  linarith only [he, mul_le_mul_of_nonneg_left (landauScale_sq v e) h.lower_pos.le]

/-- A scalar version of completion of the square, with the bracket cubed
denoted by B and the two quadratic forms by X and Y. -/
private theorem absorb_scalar {X Y D S B P μ : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hX : c * S ^ 2 ≤ 8 * (X * B)) (hY : c * P ^ 2 / B ≤ Y)
    (hD : |D| ≤ C / B * S * P) :
    -2 * μ ^ 2 * X + 2 * μ * D ≤ 4 * C ^ 2 / c ^ 2 * Y := by
  have hμ : μ * D ≤ |μ| * (C / B * S * P) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hD (abs_nonneg _)
  have hμ' : μ * D * B ≤ |μ| * C * S * P := by
    refine (mul_le_mul_of_nonneg_right hμ hB.le).trans_eq ?_
    field_simp
  have hsq := sq_nonneg (c * |μ| * S - 4 * C * P)
  rw [sub_sq, mul_pow, mul_pow c, sq_abs] at hsq
  have hX' := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ c * μ ^ 2)
  have hY' := (div_le_iff₀ hB).mp hY
  have ht : (-2 * μ ^ 2 * X + 2 * μ * D) * (c * B) ≤ 4 * C ^ 2 * P ^ 2 := by
    linarith only [hsq, hX', mul_le_mul_of_nonneg_left hμ' hc.le]
  apply le_of_mul_le_mul_right _ (show 0 < c * B by positivity)
  refine ht.trans ?_
  convert mul_le_mul_of_nonneg_left hY' (by positivity : 0 ≤ 4 * C ^ 2 / c) using 1 <;>
    field_simp

theorem directional_absorb (h : LandauAnisotropicBounds f C c)
    (v e p : Velocity) (he : ‖e‖ = 1) (μ : ℝ) :
    -2 * μ ^ 2 * landauQuadratic f v e +
      2 * μ * fderiv ℝ (fun x => landauQuadratic f x e) v p ≤
        4 * C ^ 2 / c ^ 2 * landauQuadratic f v p :=
  absorb_scalar h.lower_pos (pow_pos (bracket_pos v) 3) (h.scale_lower v e)
    (h.isotropic_lower v p) (h.directional v e p he)

/-- The Hessian part of the Bernstein identity, with the three eigenvalues
μ and corresponding unit eigenvectors e of the Hessian. -/
theorem spectral_absorb (h : LandauAnisotropicBounds f C c)
    (e : Fin 3 → Velocity) (μ : Fin 3 → ℝ) (he : ∀ i, ‖e i‖ = 1) (v p : Velocity) :
    -2 * (∑ i, μ i ^ 2 * landauQuadratic f v (e i)) +
      2 * (∑ i, μ i * fderiv ℝ (fun x => landauQuadratic f x (e i)) v p) ≤
        12 * C ^ 2 / c ^ 2 * landauQuadratic f v p := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _ : Fin 3, 4 * C ^ 2 / c ^ 2 * landauQuadratic f v p := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [mul_assoc] using h.directional_absorb v (e i) p (he i) (μ i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring

end FengWangKac.LandauAnisotropicBounds
