import FengWangKac.ItoAccumulation

/-! # Phase evolution without a pathwise continuity assumption on the drift -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

theorem accum_phase {g : ℝ → ℝ} (hg : Measurable g)
    (hs : 0 ≤ s) (hst : s ≤ t) (hi : IntegrableOn g (Ioc 0 t)) :
    phase (accum g t) - phase (accum g s) =
      ∫ r in s..t, phase (accum g r) * Complex.I * (g r : ℂ) := by
  rw [intervalIntegral.integral_of_le hst]
  exact phase_chain hs hst (accum_measurable hg)
    ((accum_continuous hi).mono (Icc_subset_Icc hs le_rfl))
    (hi.mono_set (Ioc_subset_Ioc hs le_rfl))
    (fun _ _ ha hab hb => accum_sub hi (hs.trans ha) hab hb)

end FengWangKac.Ito
