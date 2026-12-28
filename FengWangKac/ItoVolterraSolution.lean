import FengWangKac.ItoVolterra

/-! # Solving the conditional scalar equation by an integrating factor -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

theorem Volterra.solution {F : ℝ → ℂ} {z : ℂ} (h : Volterra s t z F) (hst : s ≤ t) :
    F t = F s * Complex.exp ((t - s : ℝ) * z) := by
  let G := fun r => extendIntegral s t z F r * Complex.exp ((t - r : ℝ) * z)
  have hd (r) (hr : r ∈ Icc s t) : HasDerivAt G 0 r := by
    have he : HasDerivAt (fun u : ℝ => Complex.exp ((t - u : ℝ) * z))
        (Complex.exp ((t - r : ℝ) * z) * (-1 * z)) r := by
      simp only [Complex.ofReal_sub]
      exact ((Complex.ofRealCLM.hasDerivAt (x := r)).const_sub (t:ℂ) |>.mul_const z).cexp
    have ht := (h.derivative hr).mul he
    rw [← h.agrees hr,show F r * z * Complex.exp ((t - r : ℝ) * z) +
      F r * (Complex.exp ((t - r : ℝ) * z) * (-1 * z)) = 0 by ring] at ht
    exact ht
  have he := constant_of_has_deriv_right_zero
    (show ContinuousOn G (Icc s t) from fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (Ico_subset_Icc_self hr)).hasDerivWithinAt) t (right_mem_Icc.mpr hst)
  simpa only [G,← h.agrees (right_mem_Icc.mpr hst),← h.agrees (left_mem_Icc.mpr hst),
    sub_self,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] using he

end FengWangKac.Ito
