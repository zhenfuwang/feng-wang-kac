import FengWangKac.ItoRealLift

/-! # Complex linear combinations of balances -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

namespace Balance

theorem constant (Q : Measure Ω) (ℱ : Filtration ℝ mΩ) (z : ℂ) :
    Balance Q ℱ (fun _ _ => z) (fun _ => 0) := by
  refine ⟨⟨measurable_const,fun _ _ => measurable_const,‖z‖,fun _ _ => le_rfl⟩,
    fun _ _ => integrable_zero _ _ _,?_⟩
  intro s t _ _ H _
  simp

theorem mul (h : Balance Q ℱ Z u) (z : ℂ) :
    Balance Q ℱ (fun t x => Z t x * z) (fun w => u w * z) := by
  simp_rw [mul_comm _ z]
  exact h.initial_mul (Weight.const _ _ z)

theorem add [IsFiniteMeasure Q] (h : Balance Q ℱ Z u) (g : Balance Q ℱ Y v) :
    Balance Q ℱ (fun r x => Z r x + Y r x) (fun w => u w + v w) := by
  refine ⟨⟨h.observable.joint.add g.observable.joint,
    fun t ht => (h.observable.past t ht).add (g.observable.past t ht),?_⟩,h.rate.add g.rate,?_⟩
  · obtain ⟨B,hB⟩ := h.observable.bound
    obtain ⟨C,hC⟩ := g.observable.bound
    exact ⟨B+C,fun t x => (norm_add_le _ _).trans (add_le_add (hB t x) (hC t x))⟩
  intro s t hs hst H hh
  simp_rw [mul_add]
  rw [integral_add (h.observable.integrable_mul hh hs hst) (g.observable.integrable_mul hh hs hst),
    integral_add (h.observable.integrable_mul hh hs le_rfl) (g.observable.integrable_mul hh hs le_rfl),
    integral_add ((hh.local_mul h.rate).interval hs hst) ((hh.local_mul g.rate).interval hs hst),
    ← h.eq hs hst hh,← g.eq hs hst hh]
  ring

end Balance

end FengWangKac.Ito
