import FengWangKac.ItoChainLimit

/-! # Time primitives of locally integrable real rates -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

def accum (g : ℝ → ℝ) (t : ℝ) := ∫ r in Ioc 0 t, g r

variable {g : ℝ → ℝ}

theorem accum_zero (g : ℝ → ℝ) : accum g 0 = 0 := by simp [accum]

theorem accum_continuous (hi : IntegrableOn g (Ioc 0 T)) :
    ContinuousOn (accum g) (Icc 0 T) :=
  intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hi)

theorem accum_measurable (hg : Measurable g) : Measurable (accum g) := by
  have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have h := ((hg.comp measurable_snd).indicator hm).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))
  have he (t : ℝ) : (fun r => {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}.indicator
      (g ∘ Prod.snd) (t,r)) = (Ioc 0 t).indicator g := by
    ext r
    by_cases hr : r ∈ Ioc 0 t
    · rw [indicator_of_mem hr,indicator_of_mem (show (t,r) ∈ _ from hr)]
      rfl
    rw [indicator_of_notMem hr,indicator_of_notMem (show (t,r) ∉ _ from hr)]
  simp_rw [he,integral_indicator measurableSet_Ioc] at h
  exact h.measurable

theorem accum_sub (hi : IntegrableOn g (Ioc 0 T)) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) : accum g b - accum g a = ∫ r in Ioc a b, g r := by
  have hj (r : ℝ) (hr : 0 ≤ r) (he : r ≤ T) : IntervalIntegrable g volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr
      (hi.mono_set (Ioc_subset_Ioc le_rfl he))
  have he := intervalIntegral.integral_interval_sub_left (hj b (ha.trans hab) hb)
    (hj a ha (hab.trans hb))
  rw [intervalIntegral.integral_of_le (ha.trans hab),intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_of_le hab] at he
  exact he

end FengWangKac.Ito
