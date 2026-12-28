import FengWangKac.ItoLocal

/-! # The complex exponential used to test increments -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}

def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp [phase,add_mul,Complex.exp_add]

theorem phase_cancel (a : ℝ) : phase (-a) * phase a = 1 := by
  rw [← phase_add,neg_add_cancel,phase_zero]

theorem norm_phase (a : ℝ) : ‖phase a‖ = 1 := by simp [phase]

theorem continuous_phase : Continuous phase := by unfold phase; fun_prop

theorem measurable_phase : Measurable phase := continuous_phase.measurable

theorem phase_parts (a : ℝ) : phase a = Real.cos a + Real.sin a * Complex.I := by
  simp [phase,Complex.exp_mul_I]

theorem phase_deriv (a : ℝ) : HasDerivAt phase (phase a * Complex.I) a := by
  simpa only [show Complex.ofRealCLM 1 = 1 from Complex.ofReal_one,one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := a)).mul_const Complex.I).cexp

end FengWangKac.Ito
