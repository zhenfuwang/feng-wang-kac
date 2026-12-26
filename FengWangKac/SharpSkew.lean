import FengWangKac.SharpGeometryAffine
import FengWangKac.FluxDerivative

/-!
# The skew correction in the radial flux

The skew map couples radial and tangential directions. Moving its
radial component to a cross product retains the anisotropy of the
Coulomb metric.
-/

noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace
namespace FengWangKac.Sharp.Skew

def A0 (v : Velocity) : Velocity →L[ℝ] Velocity :=
  (bracket v)⁻¹ • ContinuousLinearMap.id ℝ Velocity -
    weight v • (innerSL ℝ v).smulRight v

def K (v w : Velocity) : Velocity →L[ℝ] Velocity :=
  weight v • ((innerSL ℝ w).smulRight v - (innerSL ℝ v).smulRight w)

def divK (v w : Velocity) : Velocity :=
  ⟪gradient weight v,w⟫_ℝ • v - (⟪gradient weight v,v⟫_ℝ + 2 * weight v) • w

def B (f : Velocity → ℝ) (v w : Velocity) :=
  collisionFlux f v w - A0 v (logGradient f v) - K v w (logGradient f v)

theorem A0_apply (v p : Velocity) :
    A0 v p = (bracket v)⁻¹ • p - weight v • ⟪v,p⟫_ℝ • v := rfl

theorem K_apply (v w p : Velocity) :
    K v w p = weight v • (⟪w,p⟫_ℝ • v - ⟪v,p⟫_ℝ • w) := rfl

theorem A0_radial (v p : Velocity) :
    ⟪v,A0 v p⟫_ℝ = weight v * ⟪v,p⟫_ℝ := by
  have hv := bracket_pos v
  rw [A0_apply,inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,weight]
  field_simp
  rw [bracket_sq]
  ring

theorem K_skew (v w p q : Velocity) : ⟪p,K v w q⟫_ℝ = -⟪K v w p,q⟫_ℝ := by
  simp only [K_apply,real_inner_smul_right,real_inner_smul_left,inner_sub_left,
    inner_sub_right,real_inner_comm v p,real_inner_comm w p]
  ring

theorem K_radial (v w p : Velocity) :
    ⟪v,K v w p⟫_ℝ = ⟪w,A0 v p⟫_ℝ - weight v * ⟪w,p⟫_ℝ := by
  have hv := bracket_pos v
  simp only [K_apply,A0_apply,real_inner_smul_right,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm v w,weight]
  field_simp
  rw [bracket_sq]
  ring

theorem K_radial_cross (v w p : Velocity) :
    ⟪v,K v w p⟫_ℝ = weight v * ⟪cross v w,cross v p⟫_ℝ := by
  simp only [K_apply,real_inner_smul_right,inner_sub_right,cross_inner,
    real_inner_self_eq_norm_sq,real_inner_comm v w]
  ring

theorem B_radial (f : Velocity → ℝ) (v w : Velocity) :
    ⟪v,B f v w⟫_ℝ = ⟪w,collisionFlux f v w - A0 v (logGradient f v)⟫_ℝ -
      weight v * ⟪v-w,logGradient f v⟫_ℝ := by
  rw [B,inner_sub_right,inner_sub_right,K_radial,A0_radial,collisionFlux_radial f v w,
    inner_sub_right,inner_sub_left]
  ring

theorem norm_K (v w p : Velocity) :
    bracket v ^ 2 * ‖K v w p‖ ≤ 2 * bracket w * ‖p‖ := by
  have hv := bracket_pos v
  have hw := bracket_pos w
  rw [K_apply,norm_smul,Real.norm_of_nonneg (weight_pos _).le,weight]
  have h₁ := mul_le_mul ((abs_real_inner_le_norm w p).trans
    (mul_le_mul_of_nonneg_right (norm_le_bracket w) (norm_nonneg p)))
    (norm_le_bracket v) (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul ((abs_real_inner_le_norm v p).trans
    (mul_le_mul_of_nonneg_right (norm_le_bracket v) (norm_nonneg p)))
    (norm_le_bracket w) (norm_nonneg _) (by positivity)
  have hh := norm_sub_le (⟪w,p⟫_ℝ • v) (⟪v,p⟫_ℝ • w)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  field_simp
  linarith only [hh,h₁,h₂]

theorem radial_K (v w p : Velocity) :
    bracket v ^ 2 * |⟪v,K v w p⟫_ℝ| ≤ bracket w * ‖cross v p‖ := by
  have hv := bracket_pos v
  have hw := bracket_pos w
  have hc : ‖cross v w‖ ≤ bracket v * bracket w := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [cross_norm_sq,mul_pow]
    exact (sub_le_self _ (sq_nonneg _)).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket v) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket w) 2) (sq_nonneg _) (sq_nonneg _))
  rw [K_radial_cross,abs_mul,abs_of_pos (weight_pos _),weight]
  have hh := (abs_real_inner_le_norm _ (cross v p)).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  field_simp
  linarith only [hh]

theorem K_dual (v w p : Velocity) :
    dualSq v (K v w p) ≤ (2 * bracket w) ^ 2 * metricSq v p := by
  have hv := bracket_pos v
  have h₁ := pow_le_pow_left₀ (by positivity) (norm_K v w p) 2
  have h₂ := pow_le_pow_left₀ (by positivity) (radial_K v w p) 2
  rw [mul_pow,sq_abs] at h₂
  rw [dualSq,metricSq,weight]
  field_simp
  linarith only [h₁,h₂,sq_nonneg (bracket w * ‖cross v p‖)]

end FengWangKac.Sharp.Skew
