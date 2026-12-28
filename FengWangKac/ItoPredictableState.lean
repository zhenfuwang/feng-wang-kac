import FengWangKac.ItoPastSamples

/-! # Predictable representatives of continuous adapted processes -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
open KacProcess.Grid
variable {n k : ℕ}

variable {E : Type*} [Zero E] [MeasurableSpace E] {X : ℝ → Ω → E}

/-- A version of the state on the positive time half-line, set to zero elsewhere. -/
def state (X : ℝ → Ω → E) (w : ℝ × Ω) : E := if 0 < w.1 then X w.1 w.2 else 0

omit [MeasurableSpace E] in
theorem state_ae (X : ℝ → Ω → E) (Q : Measure Ω) (T : ℝ) :
    state X =ᵐ[window Q 0 T] Function.uncurry X := by
  filter_upwards [window_time Q 0 T] with w hw
  exact if_pos hw.1

theorem predictable_state [MetricSpace E] [BorelSpace E]
    (h : ∀ t, 0 ≤ t → Measurable[ℱ t] (X t)) (hc : ∀ x, Continuous (fun t => X t x)) :
    Measurable[predictable ℱ] (state X) := by
  letI := predictable ℱ
  refine measurable_of_tendsto_metrizable (pastSample_measurable h)
    (tendsto_pi_nhds.mpr fun w => ?_)
  by_cases ht : 0 < w.1
  · simp only [pastSample,state,if_pos ht]
    exact ((hc w.2).tendsto w.1).comp (previous_tendsto ht)
  simp only [pastSample,state,if_neg ht]
  exact tendsto_const_nhds

omit [Zero E] in
theorem measurable_of_predictable {f : ℝ × Ω → E} (hf : Measurable[predictable ℱ] f) :
    Measurable f := fun _ ha => predictable_le ℱ _ (hf ha)

end FengWangKac.Ito
