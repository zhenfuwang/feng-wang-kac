import FengWangKac.ItoIntegrates

/-! # Regularity of a scalar integral equation with constant coefficient -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

variable {F : ℝ → ℂ} {z : ℂ}

structure Volterra (s t : ℝ) (z : ℂ) (F : ℝ → ℂ) : Prop where
  integrable : IntegrableOn (fun u => F u * z) (Ioc s t)
  equation : ∀ r ∈ Icc s t, F r - F s = ∫ u in s..r, F u * z

def extendIntegral (s t : ℝ) (z : ℂ) (F : ℝ → ℂ) (r : ℝ) :=
  F s + ∫ u in s..r, F (clip s t u) * z

namespace Volterra

variable (h : Volterra s t z F)
include h

theorem continuous (hst : s ≤ t) : ContinuousOn F (Icc s t) := by
  have hi := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr h.integrable) left_mem_uIcc
  rw [uIcc_of_le hst] at hi
  exact (continuousOn_const (c := F s) |>.add hi).congr
    fun r hr => by simp only [← h.equation r hr]; ring

theorem agrees (hr : r ∈ Icc s t) : F r = extendIntegral s t z F r := by
  have he : F r = F s + ∫ u in s..r, F u * z := by rw [← h.equation r hr]; ring
  refine he.trans (congrArg (F s + ·) (intervalIntegral.integral_congr ?_))
  intro u hu
  rw [uIcc_of_le hr.1] at hu
  simp only [clip_eq (show u ∈ Icc s t from ⟨hu.1,hu.2.trans hr.2⟩)]

theorem derivative (hr : r ∈ Icc s t) :
    HasDerivAt (extendIntegral s t z F) (F r * z) r := by
  have hst := hr.1.trans hr.2
  have hc : Continuous (fun u => F (clip s t u) * z) :=
    ((h.continuous hst).comp_continuous (show Continuous (clip s t) by
      unfold clip; fun_prop) (clip_mem hst)).mul continuous_const
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s r)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa only [clip_eq hr] using hd.const_add (F s)

end Volterra

end FengWangKac.Ito
