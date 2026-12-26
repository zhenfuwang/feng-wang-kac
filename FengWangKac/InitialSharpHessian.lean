import FengWangKac.HigherScoreBasis

/-!
# From directional second derivatives to the Hilbert–Schmidt norm

Polarization and the parallelogram identity give the same bound for
the symmetric operator norm as for its scalar quadratic form. The sum
over three orthonormal columns then costs exactly a factor of three
for the squared norm.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac.InitialSharp
open Higher Bernstein

variable {B : ℝ}

private theorem homogeneous_bound (H : Velocity →L[ℝ] Velocity)
    (hb : ∀ p, ‖p‖ = 1 → |⟪H p,p⟫_ℝ| ≤ B) (x : Velocity) :
    |⟪H x,x⟫_ℝ| ≤ B * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  let p := ‖x‖⁻¹ • x
  have hp : ‖p‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  have h : ‖x‖ • p = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
  calc
    _ = |⟪H (‖x‖ • p),‖x‖ • p⟫_ℝ| := by rw [h]
    _ = |⟪H p,p⟫_ℝ| * ‖x‖ ^ 2 := by
      rw [map_smul,real_inner_smul_left,real_inner_smul_right,abs_mul,abs_mul,
        abs_of_nonneg (norm_nonneg x)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb _ hp) (sq_nonneg _)

theorem unit_column_bound (H : Velocity →L[ℝ] Velocity)
    (hH : ∀ x y, ⟪H x,y⟫_ℝ = ⟪H y,x⟫_ℝ) (hb : ∀ p, ‖p‖ = 1 → |⟪H p,p⟫_ℝ| ≤ B)
    (p : Velocity) (hp : ‖p‖ = 1) : ‖H p‖ ≤ B := by
  by_cases hz : H p = 0
  · rw [hz,norm_zero]
    exact (abs_nonneg _).trans (hb _ hp)
  let q := ‖H p‖⁻¹ • H p
  have hq : ‖q‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
  have hi : ⟪H p,q⟫_ℝ = ‖H p‖ := by
    rw [show q = ‖H p‖⁻¹ • H p from rfl,real_inner_smul_right,
      real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)]
  have he : ⟪H (p+q),p+q⟫_ℝ - ⟪H (p-q),p-q⟫_ℝ = 4 * ‖H p‖ := by
    simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      hH q p,hi]
    ring
  have hpar : ‖p+q‖ ^ 2 + ‖p-q‖ ^ 2 = 4 := by
    rw [sq,sq,parallelogram_law_with_norm ℝ,hp,hq]
    norm_num
  have h₁ := (abs_le.mp (homogeneous_bound H hb (p+q))).2
  have h₂ := (abs_le.mp (homogeneous_bound H hb (p-q))).1
  linarith only [h₁,h₂,he,congrArg (fun b => B*b) hpar]

theorem hessian_square_bound {f : Velocity → ℝ} (hf : ContDiff ℝ ∞ f) (v : Velocity)
    (hb : ∀ p, ‖p‖ = 1 → |directionalSecond f v p| ≤ B) :
    hessianSquare f v ≤ 3 * B ^ 2 := by
  let H := fderiv ℝ (gradient f) v
  have he (p q : Velocity) : ⟪H p,q⟫_ℝ = D p (D q f) v := by
    have hd := (smooth_gradient hf).differentiable (by simp) v
    simpa only [gradient_inner] using (D_inner_const hd p q).symm
  have hh : ∀ p, ‖p‖ = 1 → |⟪H p,p⟫_ℝ| ≤ B := by
    intro p hp
    rw [he, ← directionalSecond_D hf]
    exact hb _ hp
  have hc := unit_column_bound H (hessian_symmetric hf v) hh
  calc
    _ = ∑ i, ‖H (basis i)‖ ^ 2 := by
      unfold hessianSquare
      refine sum_congr rfl fun i _ => ?_
      rw [← basis_squares]
      simp only [secondPartial,he]
    _ ≤ ∑ _ : Fin 3, B ^ 2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hc _ (norm_basis i)) _
    _ = _ := by simp

end FengWangKac.InitialSharp
