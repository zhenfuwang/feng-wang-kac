import FengWangKac.ItoReplace

/-! # Real part of the characteristic identity at time zero -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

theorem phase_re (x : ℝ) : (phase x).re = Real.cos x := by
  simp only [phase_parts,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]

omit mΩ in
theorem damping_re (M : ℝ → Ω → ℝ) (d : ℝ × Ω → ℝ) (w : ℝ × Ω) :
    (damping M d w).re = -(Real.cos (M w.1 w.2) * d w / 2) := by
  simp [damping,wave,phase_re]
  ring

theorem real_integral (h : Integrable H Q) :
    (∫ x, H x ∂Q).re = ∫ x, (H x).re ∂Q :=
  (Complex.reCLM.integral_comp_comm h).symm

variable [IsFiniteMeasure Q]

theorem Process.cos_integrable (h : Process ℱ M) (Q : Measure Ω) [IsFiniteMeasure Q] (t : ℝ) :
    Integrable (fun x => Real.cos (M t x)) Q :=
  (integrable_const 1).mono' ((h.measurable t).cos.aestronglyMeasurable)
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _))

theorem Balance.cosine (h : Balance Q ℱ (wave M) (damping M d))
    (hm : Process ℱ M) (ht : 0 ≤ t) :
    (∫ x, 1 - Real.cos (M t x) ∂Q) =
      ∫ w, Real.cos (M w.1 w.2) * d w / 2 ∂window Q 0 t := by
  have he := h.eq le_rfl ht (Weight.const ℱ 0 1)
  simp only [one_mul] at he
  have hr := congrArg Complex.re he
  rw [Complex.sub_re,real_integral ((h.observable.weight ht).integrable Q),
    real_integral ((h.observable.weight le_rfl).integrable Q),real_integral (h.rate t ht)] at hr
  simp only [damping_re,wave,phase_re,hm.zero,Real.cos_zero,integral_neg] at hr
  rw [integral_sub (integrable_const _) (hm.cos_integrable Q t),← neg_sub,hr,neg_neg]

end FengWangKac.Ito
