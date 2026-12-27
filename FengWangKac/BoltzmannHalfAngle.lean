import FengWangKac.BoltzmannFrameGain

/-! # Quadratic cost of the fixed-angle change of variables -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

def VerySoft (γ : ℝ) : Prop := γ ∈ Ioc (-3:ℝ) (-2)

def FoldAngle (s : ℝ) : Prop := s ∈ Ioc (0:ℝ) (π/2)

namespace FoldAngle

theorem cos_nonneg (hs : FoldAngle s) : 0 ≤ cos s :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1,Real.pi_pos],hs.2⟩

theorem sin_nonneg (hs : FoldAngle s) : 0 ≤ sin s :=
  Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith [hs.2,Real.pi_pos])

theorem half_lower (hs : FoldAngle s) : 1/2 ≤ cos (s/2) := by
  have h : 0 ≤ cos (s/2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hs.1,Real.pi_pos],by linarith [hs.2,Real.pi_pos]⟩
  have ht := Real.cos_two_mul (s/2)
  rw [mul_div_cancel₀ s (by norm_num : (2:ℝ) ≠ 0)] at ht
  nlinarith [hs.cos_nonneg]

theorem half_pos (hs : FoldAngle s) : 0 < cos (s/2) := by linarith [hs.half_lower]

theorem half_sin (hs : FoldAngle s) : |sin (s/2)| ≤ sin s := by
  have h : 0 ≤ sin (s/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hs.1]) (by linarith [hs.2,Real.pi_pos])
  rw [abs_of_nonneg h]
  have ht := Real.sin_two_mul (s/2)
  rw [mul_div_cancel₀ s (by norm_num : (2:ℝ) ≠ 0)] at ht
  nlinarith [mul_le_mul_of_nonneg_left hs.half_lower h]

theorem half_tan (hs : FoldAngle s) : |tan (s/2)| ≤ 2*sin s := by
  rw [Real.tan_eq_sin_div_cos,abs_div,abs_of_pos hs.half_pos,div_le_iff₀ hs.half_pos]
  nlinarith [hs.half_sin,mul_le_mul_of_nonneg_left hs.half_lower hs.sin_nonneg]

theorem defect (hs : FoldAngle s) : 1 - cos s ≤ sin s ^ 2 := by
  nlinarith [Real.sin_sq_add_cos_sq s,mul_le_mul_of_nonneg_left
    (Real.cos_le_one s) hs.cos_nonneg]

theorem gain_upper (hs : FoldAngle s) (hγ : VerySoft γ) :
    gainFactor γ s ≤ (cos (s/2))⁻¹ := by
  rw [gainFactor,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge hs.half_pos (Real.cos_le_one _) (by linarith [hγ.2])

theorem gain_le (hs : FoldAngle s) (hγ : VerySoft γ) : gainFactor γ s ≤ 2 :=
  (hs.gain_upper hγ).trans ((inv_le_iff_one_le_mul₀ hs.half_pos).mpr (by linarith [hs.half_lower]))

theorem gain_ge (hs : FoldAngle s) (hγ : VerySoft γ) : 1 ≤ gainFactor γ s := by
  have h := Real.rpow_le_rpow_of_exponent_ge hs.half_pos (Real.cos_le_one _)
    (show -3-γ ≤ 0 by linarith [hγ.1])
  rwa [Real.rpow_zero] at h

theorem gain_defect (hs : FoldAngle s) (hγ : VerySoft γ) :
    |gainFactor γ s - 1| ≤ 2 * sin s ^ 2 := by
  have h : 1 - cos (s/2) ≤ sin s ^ 2 := by
    nlinarith [sq_le_sq.mpr ((hs.half_sin).trans (le_abs_self _)),Real.sin_sq_add_cos_sq (s/2),
      mul_le_mul_of_nonneg_left (Real.cos_le_one (s/2)) hs.half_pos.le]
  rw [abs_of_nonneg (sub_nonneg.mpr (hs.gain_ge hγ))]
  refine sub_le_iff_le_add.mpr ((hs.gain_upper hγ).trans ?_)
  rw [inv_le_iff_one_le_mul₀ hs.half_pos]
  nlinarith [mul_le_mul_of_nonneg_left hs.half_lower (sq_nonneg (sin s))]

theorem kick_le (hs : FoldAngle s) (x : Spin) : ‖kick s x‖ ≤ sin s * |x.1| := by
  rw [kick_norm]
  exact mul_le_mul_of_nonneg_right hs.half_sin (abs_nonneg _)

theorem recoil_le (hs : FoldAngle s) (x : Spin) : ‖recoil s x‖ ≤ 2*sin s * |x.1| := by
  rw [recoil,spinTangent,norm_smul,Real.norm_eq_abs,spoke_norm]
  exact mul_le_mul_of_nonneg_right hs.half_tan (abs_nonneg _)

end FoldAngle

end FengWangKac.Boltzmann
