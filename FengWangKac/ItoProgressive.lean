import FengWangKac.ItoDrift

/-! # Adaptation of time integrals by clipping the rate -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

structure Rate (Q : Measure Ω) (ℱ : Filtration ℝ mΩ) (d : ℝ × Ω → ℝ) : Prop where
  joint : Measurable d
  clipped : ∀ t, 0 ≤ t → Measurable[(borel ℝ).prod (ℱ t)]
    (fun w : ℝ × Ω => d (clip 0 t w.1,w.2))
  integrable : Local Q d

namespace Rate

theorem neg (h : Rate Q ℱ d) : Rate Q ℱ (fun w => -d w) :=
  ⟨h.joint.neg,fun r hr => (h.clipped r hr).neg,fun T ht => (h.integrable T ht).neg⟩

theorem adapted (h : Rate Q ℱ d) (ht : 0 ≤ t) :
    Measurable[ℱ t] (driftIntegral d t) := by
  let g := fun w : ℝ × Ω => d (clip 0 t w.1,w.2)
  have he : driftIntegral d t = driftIntegral g t := by
    funext x
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact congrArg (fun a => d (a,x)) (clip_eq (Ioc_subset_Icc_self hr)).symm
  rw [he]
  exact drift_section (mΩ := ℱ t) (h.clipped t ht) t

end Rate

end FengWangKac.Ito
