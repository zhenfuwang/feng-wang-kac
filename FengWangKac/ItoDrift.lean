import FengWangKac.ItoAccumulationChain

/-! # Joint measurability and time sections of random integrals -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

def driftIntegral (d : ℝ × Ω → ℝ) (t : ℝ) (x : Ω) : ℝ :=
  accum (fun r => d (r,x)) t

omit mΩ in
theorem drift_zero (d : ℝ × Ω → ℝ) (x : Ω) : driftIntegral d 0 x = 0 := accum_zero _

theorem drift_section (hd : Measurable d) (t : ℝ) : Measurable (driftIntegral d t) :=
  (hd.stronglyMeasurable.integral_prod_left'
    (μ := (volume : Measure ℝ).restrict (Ioc 0 t))).measurable

theorem drift_joint (hd : Measurable d) :
    Measurable (Function.uncurry (driftIntegral d)) := by
  let A := {p : (ℝ × Ω) × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.1}
  have hm : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  let g := fun p : (ℝ × Ω) × ℝ => d (p.2,p.1.2)
  have hg : Measurable g :=
    hd.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h := (hg.indicator hm).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))
  have he (w : ℝ × Ω) : (fun r => A.indicator g (w,r)) =
      (Ioc 0 w.1).indicator (fun r => d (r,w.2)) := by
    ext r
    by_cases hr : r ∈ Ioc 0 w.1
    · rw [indicator_of_mem hr,indicator_of_mem (show (w,r) ∈ A from hr)]
    rw [indicator_of_notMem hr,indicator_of_notMem (show (w,r) ∉ A from hr)]
  simp_rw [he,integral_indicator measurableSet_Ioc] at h
  exact h.measurable

end FengWangKac.Ito
