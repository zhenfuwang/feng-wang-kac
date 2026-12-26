import FengWangKac.SharpCrowded
import FengWangKac.SharpCubicMoment
import FengWangKac.ProjectedDefectEstimate

/-!
# The centered radial flux

When the second velocity is small, tangency moves the radial factor to
that velocity. Otherwise the energy in its range is charged to the pivot
label. This gives a cap on the sum for each nonexceptional pivot.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {G H B R c M : ℝ}

def radialTest (f : Velocity → ℝ) (R : ℝ) (v w : Velocity) :=
  ⟪v,centeredSmallFlux f R v w⟫_ℝ

theorem radial_swap (f : Velocity → ℝ) (R : ℝ) (v w : Velocity) :
    ⟪v,smallFlux f R v w⟫_ℝ = ⟪w,smallFlux f R v w⟫_ℝ := by
  simp only [smallFlux,real_inner_smul_right,collisionFlux_radial f v w]

theorem separated_flux (h : FluxBounds f G H) (R : ℝ) {v w : Velocity}
    (hw : bracket w ≤ bracket v / 2) : ‖smallFlux f R v w‖ ≤ 3 * G := by
  have hd : bracket v + bracket w ≤ 3 * ‖v-w‖ := by
    linarith only [hw,bracket_le_dist_add v w]
  have hn : 0 < ‖v-w‖ := by linarith only [hd,bracket_pos v,bracket_pos w]
  have hk := mul_nonneg (fluxCutoff_nonneg R v) (fluxCutoff_nonneg R w)
  rw [smallFlux,norm_smul,Real.norm_of_nonneg hk]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (mul_le_one₀ (fluxCutoff_le_one R v) (fluxCutoff_nonneg R w)
      (fluxCutoff_le_one R w))).trans ?_
  refine (norm_coulomb_le _ _).trans ((div_le_iff₀ hn).mpr ?_)
  exact (h.gradient_difference v w).trans
    ((mul_le_mul_of_nonneg_left hd h.gradient_nonneg).trans_eq (by ring))

structure RadialBound (f : Velocity → ℝ) (G H R B : ℝ) : Prop where
  coeff : 3 * G + 5 * H ≤ B
  mean : ∀ v, |⟪v,smallMeanFlux f R v⟫_ℝ| ≤ B

theorem radial_bound (h : FluxBounds f G H) (hb : RadialBound f G H R B)
    (v w : Velocity) :
    |radialTest f R v w| ≤ (2*B) * bracket v * bracket w ^ 2 ∧
    |radialTest f R v w| ≤ (2*B) * bracket w ^ 3 ∧
    |radialTest f R v w| ≤ (2*B) * (bracket w ^ 2 +
      bracket v * velocityTailEnergy (bracket v/2) w) := by
  have hb₀ := hb.coeff
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  have hb' : 0 ≤ B := by linarith
  have hv := bracket_ge_one v
  have hw := bracket_ge_one w
  have h₁ : ‖smallFlux f R v w‖ ≤ B * bracket w ^ 2 :=
    (h.smallFlux_right _ _ _).trans (mul_le_mul_of_nonneg_right hb₀ (sq_nonneg _))
  have hp := (abs_real_inner_le_norm v _).trans
    (mul_le_mul (norm_le_bracket v) h₁ (norm_nonneg _) (bracket_pos v).le)
  have hq := (abs_real_inner_le_norm w _).trans
    (mul_le_mul (norm_le_bracket w) h₁ (norm_nonneg _) (bracket_pos w).le)
  rw [← radial_swap] at hq
  have hu : |radialTest f R v w| ≤ |⟪v,smallFlux f R v w⟫_ℝ| + B := by
    rw [radialTest,centeredSmallFlux,inner_sub_right]
    exact (abs_sub _ _).trans (add_le_add le_rfl (hb.mean v))
  have hr := mul_le_mul_of_nonneg_left (one_le_pow₀ hw (n := 2)) hb'
  have hs := mul_le_mul_of_nonneg_right hv (mul_nonneg hb' (sq_nonneg (bracket w)))
  refine ⟨by linarith only [hu,hp,hr,hs],?_,?_⟩
  · linarith only [hu,hq,mul_le_mul_of_nonneg_left (one_le_pow₀ hw (n := 3)) hb']
  rw [velocityTailEnergy]
  split_ifs with hd
  · linarith only [hu,hp,hr,hs,mul_nonneg hb' (sq_nonneg (bracket w))]
  rw [mul_zero,add_zero]
  have hh : ‖smallFlux f R v w‖ ≤ B :=
    (separated_flux h R (le_of_not_gt hd)).trans (by linarith)
  rw [radial_swap] at hu
  have hy := (abs_real_inner_le_norm w _).trans (mul_le_mul (norm_le_bracket w) hh
    (norm_nonneg _) (bracket_pos w).le)
  linarith only [hu,hy,hr,mul_le_mul_of_nonneg_left (le_self_pow₀ hw (by decide : 2 ≠ 0)) hb']

end FengWangKac.Sharp
