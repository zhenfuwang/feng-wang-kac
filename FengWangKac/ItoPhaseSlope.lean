import FengWangKac.ItoFactor
import Mathlib.Analysis.Calculus.DSlope

/-! # Continuous divided differences of the complex exponential -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

def chord (a b : ℝ) : ℂ := phase a * dslope phase 0 (b-a)

theorem chord_self (a : ℝ) : chord a a = phase a * Complex.I := by
  rw [chord,sub_self,dslope_same,(phase_deriv 0).deriv,phase_zero,one_mul]

theorem chord_mul (a b : ℝ) : chord a b * ((b-a : ℝ) : ℂ) = phase b - phase a := by
  have he := sub_smul_dslope phase 0 (b-a)
  rw [sub_zero,Complex.real_smul,phase_zero] at he
  rw [chord,mul_assoc,mul_comm (dslope _ _ _),he,mul_sub,← phase_add]
  simp

theorem chord_continuous : Continuous (fun w : ℝ × ℝ => chord w.1 w.2) := by
  have hd : Continuous (dslope phase 0) := by
    rw [continuous_iff_continuousAt]
    intro b
    by_cases hb : b = 0
    · subst b
      exact continuousAt_dslope_same.mpr (phase_deriv _).differentiableAt
    exact (continuousAt_dslope_of_ne hb).mpr continuous_phase.continuousAt
  exact (continuous_phase.comp continuous_fst).mul (hd.comp (continuous_snd.sub continuous_fst))

theorem phase_lipschitz (a b : ℝ) : ‖phase b - phase a‖ ≤ ‖b-a‖ := by
  have hb (x : ℝ) (_ : x ∈ Set.univ) : ‖deriv phase x‖ ≤ 1 := by
    rw [(phase_deriv x).deriv,norm_mul,norm_phase,Complex.norm_I,one_mul]
  simpa only [one_mul] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (phase_deriv x).differentiableAt) hb convex_univ (mem_univ a) (mem_univ b)

theorem norm_chord (a b : ℝ) : ‖chord a b‖ ≤ 1 := by
  by_cases h : b = a
  · subst b
    rw [chord_self,norm_mul,norm_phase,Complex.norm_I,one_mul]
  have he := phase_lipschitz a b
  rw [← chord_mul,norm_mul,Complex.norm_real] at he
  exact le_of_mul_le_mul_right (he.trans_eq (one_mul _).symm) (norm_pos_iff.mpr (sub_ne_zero.mpr h))

end FengWangKac.Ito
