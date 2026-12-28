import FengWangKac.ItoProgressive

/-! # Almost sure continuity and phase increments of an adapted primitive -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

namespace Rate

variable [IsFiniteMeasure Q] (h : Rate Q ℱ d)
include h

theorem path_integrable (hT : 0 ≤ T) :
    ∀ᵐ x ∂Q, IntegrableOn (fun r => d (r,x)) (Ioc 0 T) :=
  (h.integrable T hT).prod_left_ae

theorem continuous : ∀ᵐ x ∂Q, ContinuousOn (fun t => driftIntegral d t x) (Ici 0) := by
  have he := ae_all_iff.mpr fun n : ℕ => h.path_integrable (Nat.cast_nonneg n)
  filter_upwards [he] with x hx
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  rw [← continuousWithinAt_inter (Iic_mem_nhds hn),Ici_inter_Iic]
  exact accum_continuous (hx n) t ⟨ht,hn.le⟩

theorem phase_eq (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ x ∂Q, phase (driftIntegral d t x) - phase (driftIntegral d s x) =
      ∫ r in s..t, phase (driftIntegral d r x) * Complex.I * (d (r,x) : ℂ) := by
  filter_upwards [h.path_integrable (hs.trans hst)] with x hx
  exact accum_phase (h.joint.comp (measurable_id.prodMk measurable_const)) hs hst hx

end Rate

end FengWangKac.Ito
