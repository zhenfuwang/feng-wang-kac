import FengWangKac.ItoFourthContinuous

/-! # Bounding a space-time integral by a uniform bound on the time slices -/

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

variable [IsFiniteMeasure Q]

theorem window_upper {f : ℝ × Ω → ℝ} (hst : s ≤ t)
    (hi : Integrable f (window Q s t)) (hb : ∀ r ∈ Ioc s t, (∫ x, f (r,x) ∂Q) ≤ B) :
    (∫ w, f w ∂window Q s t) ≤ (t-s)*B := by
  rw [integral_prod _ hi]
  refine (integral_mono_ae hi.integral_prod_left (integrable_const B) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using hb r hr
  rw [← intervalIntegral.integral_of_le hst,intervalIntegral.integral_const,smul_eq_mul]

theorem Process.sineFourth_window (hm : Process ℱ M) (Q : Measure Ω) [IsFiniteMeasure Q]
    (hr : 0 < r) (s t : ℝ) :
    Integrable (fun w => sineFourth r (M w.1 w.2)) (window Q s t) := by
  have hc : Continuous (sineFourth r) := by unfold sineFourth sineSq; fun_prop
  refine (integrable_const ((1/r)^4)).mono' (hc.measurable.comp hm.joint).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (show 0 ≤ sineFourth r _ from sq_nonneg _)]
  exact sineFourth_bound hr _

end FengWangKac.Ito
