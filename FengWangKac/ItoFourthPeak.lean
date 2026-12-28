import FengWangKac.ItoFourthInequality

/-! # Absorbing the peak moment on a time interval -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}

omit [BorelSpace E] [SecondCountableTopology E]

theorem Family.probe_bound [IsFiniteMeasure Q] (h : Family Q ℱ S) (hp : p ∈ S)
    (hz : p.2 s = 0) (hs : 0 ≤ s) (hst : s < t) (hr : 0 < r)
    (hi : Integrable (fun w => ‖p.1 w‖^4) (window Q s t)) :
    fourthMean Q p.2 r t ≤ 36 * (t-s) * (∫ w, ‖p.1 w‖^4 ∂window Q s t) := by
  obtain ⟨b,hb,hm⟩ := h.peak_fourth hp hz hs hst.le hr
  have hc := sub_pos.mpr hst
  have he := h.probe_inequality hp hz hs hb.1 hr hc
    (hi.mono_measure (window_mono Q le_rfl hb.2))
    (fun a ha => hm a ⟨ha.1,ha.2.trans hb.2⟩)
  have hB : 0 ≤ fourthMean Q p.2 r b := integral_nonneg fun _ => sq_nonneg _
  have hl := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hb.2 s) hB)
    (by positivity : 0 ≤ (2*(t-s))⁻¹)
  have hu := integral_mono_measure (window_mono Q le_rfl hb.2)
    (ae_of_all _ fun _ => by positivity) hi
  have hx := he.trans (add_le_add hl
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 18*(t-s))))
  rw [show (2*(t-s))⁻¹ * ((t-s)*fourthMean Q p.2 r b) =
    fourthMean Q p.2 r b / 2 by field_simp] at hx
  refine (hm t (right_mem_Icc.mpr hst.le)).trans ?_
  linarith only [hx]

end FengWangKac.Ito
