import FengWangKac.SharpPowerData

/-! # Initial Fisher control for the mollified profile from one derivative -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}

variable {l G H h : ℝ}

namespace PowerData

variable (d : PowerData l L G H u)
include d

theorem averaged_profile (hh : 0 < h) (hh' : h ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    GaussianProfile (lowerScale l L) (upperScale l L) (smooth h (u t)) :=
  smooth_profile d.lower d.upper (d.profile t ht) (d.diff t ht).continuous hh hh'

theorem averaged_initial (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ J : ℝ, ∀ v, ‖logGradient (smooth h (u 0)) v‖ ≤ J * bracket v := by
  obtain ⟨A,hA,ha⟩ := d.score
  have hi := d.initial
  have hp := (d.profile 0 le_rfl).pos
  have hp' := (d.averaged_profile hh hh' 0 le_rfl).pos
  have hd := (smooth_contDiff hi.continuous hh).differentiable (by simp)
  refine ⟨2*A,fun v => ?_⟩
  apply le_of_mul_le_mul_left _ (hp' v)
  rw [← Real.norm_of_nonneg (hp' v).le,← norm_smul,
    ← gradient_eq_density_smul_logGradient hd hp',Real.norm_of_nonneg (hp' v).le,
    gradient_smooth hi hh]
  refine smooth_norm_le hi.continuous _ _ fun y hy => ?_
  rw [gradient_eq_density_smul_logGradient (hi.differentiable le_rfl) hp,norm_smul,
    Real.norm_of_nonneg (hp _).le,mul_comm 2 A,mul_assoc A]
  exact mul_le_mul_of_nonneg_left ((ha _).trans
    (mul_le_mul_of_nonneg_left (bracket_shift hh hh' v y hy) hA)) (hp _).le

end PowerData

end FengWangKac.Sharp
