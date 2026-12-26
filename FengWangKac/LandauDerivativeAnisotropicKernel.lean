import FengWangKac.LandauDerivative

/-!
# Anisotropic kernel estimates in Section 2.2

The triangle inequality for the bracket and bilinearity of the cross
product give a global estimate with one extra velocity weight. This
replaces a split into near and far integration regions. The derivative
formula retains the cancellation when the direction of differentiation
agrees with the direction of the quadratic form.
-/

noncomputable section

open Real
open scoped InnerProductSpace

namespace FengWangKac

theorem landauKernel_derivative (p q : Velocity) {z : Velocity} (hz : z ≠ 0) :
    fderiv ℝ (landauKernel p) z q =
      2 * ⟪cross z p, cross q p⟫_ℝ / ‖z‖ ^ 3 -
        3 * ‖cross z p‖ ^ 2 * ⟪z, q⟫_ℝ / ‖z‖ ^ 5 := by
  have hn := norm_ne_zero_iff.mpr hz
  have hd (y r : Velocity) : HasDerivAt (fun t : ℝ => y + t • r) r 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const r).const_add y
  have h₁ := (landauKernel_diff p hz).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hd z q) (by simp)
  have hn' := (hd z q).norm_sq.sqrt (by simpa using pow_ne_zero 2 hn)
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] at hn'
  have h₂ := (hd (cross z p) (cross q p)).norm_sq.div (hn'.pow 3)
    (by simpa using pow_ne_zero 3 hn)
  have he : landauKernel p ∘ (fun t : ℝ => z + t • q) =
      (fun t : ℝ => ‖cross z p + t • cross q p‖ ^ 2) / (fun t : ℝ => ‖z + t • q‖ ^ 3) := by
    ext t
    simp [landauKernel, coulomb_quadratic, map_add, map_smul]
  rw [he] at h₁
  rw [h₁.unique h₂]
  simp only [zero_smul, add_zero]
  norm_num
  field_simp

theorem cross_le_product (v p : Velocity) : ‖cross v p‖ ≤ ‖v‖ * ‖p‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [cross_norm_sq, mul_pow]
  exact sub_le_self _ (sq_nonneg _)

/-- Size of a direction for the anisotropic Coulomb quadratic form. -/
def landauScale (v p : Velocity) : ℝ := 2 * ‖p‖ + ‖cross v p‖

theorem landauScale_nonneg (v p : Velocity) : 0 ≤ landauScale v p := by
  unfold landauScale
  positivity

theorem landauScale_sq (v p : Velocity) :
    landauScale v p ^ 2 ≤ 8 * (‖p‖ ^ 2 + ‖cross v p‖ ^ 2) := by
  unfold landauScale
  linarith only [sq_nonneg (2 * ‖p‖ - ‖cross v p‖), sq_nonneg ‖cross v p‖]

/-- The factor gained from the radial direction is uniform right up to
the singularity at the collision diagonal. -/
theorem bracket_mul_cross_le (v w p : Velocity) :
    bracket v * ‖cross (v - w) p‖ ≤ ‖v - w‖ * bracket w * landauScale v p := by
  have h₁ := cross_le_product (v - w) p
  have h₂ : ‖cross (v - w) p‖ ≤ ‖cross v p‖ + bracket w * ‖p‖ := by
    rw [map_sub, LinearMap.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl ((cross_le_product w p).trans
      (mul_le_mul_of_nonneg_right (norm_le_bracket w) (norm_nonneg _))))
  have h₃ := mul_le_mul_of_nonneg_right (bracket_le_dist_add v w) (norm_nonneg (cross (v-w) p))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (bracket_pos w).le
  have h₅ := mul_le_mul_of_nonneg_left h₂ (norm_nonneg (v-w))
  have h₆ := mul_le_mul_of_nonneg_right (bracket_ge_one w)
    (mul_nonneg (norm_nonneg (v-w)) (norm_nonneg (cross v p)))
  unfold landauScale
  linarith only [h₃, h₄, h₅, h₆]

theorem landauKernel_anisotropic (v w p : Velocity) (hne : v ≠ w) :
    ‖landauKernel p (v - w)‖ ≤
      landauScale v p ^ 2 / bracket v ^ 2 * (bracket w ^ 2 / ‖v - w‖) := by
  have hd := norm_sub_pos_iff.mpr hne
  have hv := bracket_pos v
  have hs := pow_le_pow_left₀ (mul_nonneg hv.le (norm_nonneg _)) (bracket_mul_cross_le v w p) 2
  rw [landauKernel, Real.norm_of_nonneg (coulomb_nonneg _ _), coulomb_quadratic]
  field_simp
  linarith only [hs]

/-- The first summand vanishes for the cubic expression in Bernstein's
identity. The second summand contains two anisotropic factors. -/
def landauMixedScale (v p q : Velocity) : ℝ :=
  2 * bracket v * landauScale v p * ‖cross q p‖ + 3 * landauScale v p ^ 2 * ‖q‖

theorem landauMixedScale_nonneg (v p q : Velocity) : 0 ≤ landauMixedScale v p q := by
  have hv := bracket_pos v
  have hs := landauScale_nonneg v p
  unfold landauMixedScale
  positivity

theorem landauKernel_derivative_anisotropic (v w p q : Velocity) (hne : v ≠ w) :
    ‖fderiv ℝ (landauKernel p) (v-w) q‖ ≤
      landauMixedScale v p q / bracket v ^ 2 * (bracket w ^ 2 / ‖v-w‖ ^ 2) := by
  have hd := norm_sub_pos_iff.mpr hne
  have hv := bracket_pos v
  have hw := bracket_pos w
  have hs := landauScale_nonneg v p
  have he := bracket_mul_cross_le v w p
  have he' := he.trans (show ‖v - w‖ * bracket w * landauScale v p ≤
      ‖v - w‖ * bracket w ^ 2 * landauScale v p from by
    gcongr; exact le_self_pow₀ (bracket_ge_one w) (by decide))
  rw [landauKernel_derivative p q (sub_ne_zero.mpr hne)]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_div, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)),
    Real.norm_of_nonneg (by positivity : 0 ≤ (3 : ℝ)),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖v-w‖ ^ 3),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖v-w‖ ^ 5),
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  rw [landauMixedScale, add_div, add_mul]
  apply add_le_add
  · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_real_inner_le_norm _ _) (by positivity)) (by positivity)).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right he' (norm_nonneg (cross q p))]
  · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_real_inner_le_norm _ _) (by positivity)) (by positivity)).trans ?_
    have he₂ := pow_le_pow_left₀ (mul_nonneg hv.le (norm_nonneg _)) he 2
    field_simp
    linarith only [mul_le_mul_of_nonneg_right he₂ (norm_nonneg q)]

end FengWangKac
