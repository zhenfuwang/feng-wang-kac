import FengWangKac.RotationCoordinates

/-!
# Radial and angular squares

With a logarithmic radial slope between minus three and three,
completion of the radial square still leaves enough angular energy
to use the constant 12/5. One fortieth of the full square is
reserved for the derivative of a compact cutoff.
-/

noncomputable section
open Real InnerProductSpace
open scoped ContDiff InnerProductSpace Matrix

namespace FengWangKac.Rotation

def angularEnergy (Y : Velocity → ℝ) (r : Velocity) := ∑ i, (X i Y r)^2

theorem angularEnergy_eq (Y : Velocity → ℝ) (r : Velocity) :
    angularEnergy Y r = ‖r‖^2 * ‖gradient Y r‖^2 - ⟪r,gradient Y r⟫_ℝ^2 := by
  have he (i : Fin 3) : X i Y r = (cross r (gradient Y r)) i := by
    have ha : ⟪gradient Y r,rot i r⟫_ℝ = ⟪axis i,cross r (gradient Y r)⟫_ℝ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
      change ((axis i).ofLp ⨯₃ r.ofLp) ⬝ᵥ (gradient Y r).ofLp =
        (r.ofLp ⨯₃ (gradient Y r).ofLp) ⬝ᵥ (axis i).ofLp
      rw [dotProduct_comm, dotProduct_comm _ (axis i).ofLp]
      exact triple_product_permutation _ _ _
    rw [show X i Y r = ⟪gradient Y r,rot i r⟫_ℝ by
      rw [X,gradient,toDual_symm_apply],ha]
    simp [axis,EuclideanSpace.inner_single_left]
  rw [← cross_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [angularEnergy,he,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,sq,dotProduct]
  rfl

private theorem scalar {a b y : ℝ} (hb : |b| ≤ 3) :
    0 ≤ 39/40 * a^2 + b*y*a + 39/40 * (12/5) * y^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at h
  linarith only [sq_nonneg (39*a + 20*b*y), mul_le_mul_of_nonneg_right h (sq_nonneg y),
    sq_nonneg y]

theorem radial_square {b : ℝ} (hb : |b| ≤ 3) (Y : Velocity → ℝ) (r : Velocity) :
    39/40 * (angularEnergy Y r - 12/5 * Y r ^ 2) ≤
      39/40 * ‖r‖^2 * ‖gradient Y r‖^2 + b * Y r * ⟪r,gradient Y r⟫_ℝ := by
  rw [angularEnergy_eq]
  linarith only [scalar (a := ⟪r,gradient Y r⟫_ℝ) (y := Y r) hb]

theorem cutoff_square (χ y : ℝ) (u v : Velocity) :
    -(40 * ‖u‖^2 * y^2) ≤ χ^2 * ‖v‖^2 / 40 + 2*χ*y*⟪u,v⟫_ℝ := by
  have h := sq_nonneg ‖(40*y) • u + χ • v‖
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at h
  linarith only [h]

end FengWangKac.Rotation
