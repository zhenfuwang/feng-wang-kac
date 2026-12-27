import FengWangKac.SharpCrossFarKernel

/-! # Absolute integrability away from the diagonal -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Cross
open DualFlux

variable {N r : ℕ} {l L G H p M B D I c Q d : ℝ} {f g s : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}

theorem weighted_norm_int (hm : Measurable s) (hs : ∀ v, 0 ≤ s v)
    (hφ : Continuous φ) (hi : Integrable (fun v => cost φ v * s v))
    (hb : Integrable (fun v => bracket v^3 * s v)) :
    Integrable (fun v => ‖φ v‖ * s v) := by
  refine (hb.add'' hi).mono' (hφ.norm.measurable.mul hm).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hs v)),← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hs v)
  have ht : ‖φ v‖^2 ≤ bracket v^3 * cost φ v := metric_major v (φ v)
  have hh : 0 ≤ cost φ v := metricSq_nonneg _ _
  have he := pow_nonneg (bracket_pos v).le 3
  nlinarith only [sq_nonneg (bracket v^3 - cost φ v),ht,hh,he,sq_nonneg ‖φ v‖]

theorem farInput_le (hd : 0 < d) (hs : ∀ v, 0 ≤ s v) (φ : Velocity → Velocity)
    (v p w : Velocity) : ‖farInput d s φ v p w‖ ≤ ‖p‖/d * (‖φ w‖ * s w) := by
  have hw := hs w
  rw [farInput]
  rcases le_total ‖v-w‖ d with hu|hu
  · rw [far_zero hd hu,zero_mul,zero_mul,norm_zero]; positivity
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hw,Real.norm_of_nonneg (far_mem d v w).1,
    ← mul_assoc (‖p‖/d)]
  refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _)
    (far_mem d v w).2).trans ?_) hw
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    ((norm_coulomb_le _ _).trans (div_le_div_of_nonneg_left (norm_nonneg _) hd hu))
    (norm_nonneg _)).trans_eq (by ring))

theorem farInput_int (hd : 0 < d) (hs : ∀ v, 0 ≤ s v) (hm : Measurable s)
    (hφ : Continuous φ) (hi : Integrable (fun v => ‖φ v‖ * s v)) (v p : Velocity) :
    Integrable (farInput d s φ v p) := by
  have hz : Measurable (fun w : Velocity => v-w) := measurable_const.sub measurable_id
  have ha := measurable_coulomb.comp (hz.prodMk hφ.measurable)
  have hx := (innerSL ℝ p).continuous.measurable.comp ha
  have hu := (measurable_far d).comp ((measurable_const (a := v)).prodMk
    (show Measurable (fun w : Velocity => w) from measurable_id))
  have hj : Measurable (farInput d s φ v p) := by
    simpa only [Function.comp_def,innerSL_apply,farInput] using (hu.mul hx).mul hm
  exact (hi.const_mul (‖p‖/d)).mono' hj.aestronglyMeasurable
    (ae_of_all _ (farInput_le hd hs φ v p))

theorem farTerm_eq (d : ℝ) (f s : Velocity → ℝ) (φ : Velocity → Velocity)
    (v w : Velocity) :
    farTerm d f s φ (v,w) = farInput d s φ v (φ v) w * f v := by
  simp only [farTerm,mixed,farInput,mul_assoc]

theorem farTerm_int (hd : 0 < d) (hf : ∀ v, 0 ≤ f v) (hs : ∀ v, 0 ≤ s v)
    (hfm : Measurable f) (hm : Measurable s) (hφ : Continuous φ)
    (hi : Integrable (fun v => ‖φ v‖ * s v)) (hj : Integrable (fun v => ‖φ v‖ * f v)) :
    Integrable (farTerm d f s φ) := by
  have hx : Measurable (farTerm d f s φ) :=
    (measurable_far d).mul (measurable_mixed hfm hm hφ.measurable)
  refine ((hj.div_const d).mul_prod hi).mono' hx.aestronglyMeasurable ?_
  filter_upwards with z
  rcases z with ⟨v,w⟩
  simp only [farTerm_eq,norm_mul,Real.norm_of_nonneg (hf _)]
  exact (mul_le_mul_of_nonneg_right (farInput_le hd hs φ v (φ v) w) (hf v)).trans_eq (by ring)

end FengWangKac.Sharp.Cross
