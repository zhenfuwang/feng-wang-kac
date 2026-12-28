import FengWangKac.ItoUnit
import Mathlib.Probability.Process.Filtration

/-! # Bounded tests measurable with respect to the past -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

structure Weight (ℱ : Filtration ℝ mΩ) (s : ℝ) (H : Ω → ℂ) : Prop where
  past : Measurable[ℱ s] H
  bound : ∃ C : ℝ, ∀ x, ‖H x‖ ≤ C

namespace Weight

theorem measurable (h : Weight ℱ s H) : Measurable H :=
  h.past.mono (ℱ.le s) le_rfl

theorem later (h : Weight ℱ s H) (hst : s ≤ t) : Weight ℱ t H :=
  ⟨h.past.mono (ℱ.mono hst) le_rfl,h.bound⟩

theorem const (ℱ : Filtration ℝ mΩ) (s : ℝ) (z : ℂ) :
    Weight ℱ s (fun _ => z) := ⟨measurable_const,‖z‖,fun _ => le_rfl⟩

theorem mul (h : Weight ℱ s H) (g : Weight ℱ s G) :
    Weight ℱ s (fun x => H x * G x) := by
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨B,hB⟩ := g.bound
  refine ⟨h.past.mul g.past,C*B,fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

theorem integrable (h : Weight ℱ s H) (Q : Measure Ω) [IsFiniteMeasure Q] :
    Integrable H Q := by
  obtain ⟨C,hC⟩ := h.bound
  exact (integrable_const C).mono' h.measurable.aestronglyMeasurable (ae_of_all _ hC)

theorem indicator (h : Weight ℱ s H) (hD : MeasurableSet[ℱ s] D) :
    Weight ℱ s (D.indicator H) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨h.past.indicator hD,C,fun x => (norm_indicator_le_norm_self H x).trans (hC x)⟩

theorem local_mul (h : Weight ℱ s H) (hu : Local Q u) :
    Local Q (fun w => H w.2 * u w) := by
  obtain ⟨C,hC⟩ := h.bound
  exact hu.bdd_mul (h.measurable.comp measurable_snd) (fun w => hC w.2)

end Weight

end FengWangKac.Ito
