import FengWangKac.ItoUnitField

/-! # Uniform control of the mean-square error of stochastic sums -/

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

theorem Family.step_error (h : Family Q ℱ S) (hp : p ∈ S) (hq : q ∈ S)
    (ht : t ∈ Icc 0 T) :
    Integrable (fun x => (p.2 t x - q.2 t x)^2) Q ∧
      (∫ x, (p.2 t x - q.2 t x)^2 ∂Q) ≤ error Q T p.1 q.1 := by
  refine ⟨h.square_integrable (S.sub_mem hp hq) ht.1,?_⟩
  rw [h.dist_isometry hp hq ht.1]
  exact integral_mono_measure (window_mono Q le_rfl ht.2) (ae_of_all _ fun _ => sq_nonneg _)
    (((h hp).field.sub (h hq).field).integrable T (ht.1.trans ht.2))

omit [IsFiniteMeasure Q] in
theorem Family.unit_error {f g : ℝ × Ω → ℝ} (h : Family Q ℱ S) (hp : p ∈ S)
    (hq : (fun w => f w • u w,M) ∈ S) (hu : UnitField Q u)
    (he : ∀ w, p.1 w = g w • u w) (ht : 0 ≤ T) :
    Integrable (fun w => ‖g w - f w‖^2) (window Q 0 T) ∧
      error Q T g f = error Q T p.1 (fun w => f w • u w) := by
  have hi := ((h hp).field.sub (h hq).field).integrable T ht
  exact ⟨hi.congr (hu.error_ae he ht f),integral_congr_ae (hu.error_ae he ht f).symm⟩

end FengWangKac.Ito
