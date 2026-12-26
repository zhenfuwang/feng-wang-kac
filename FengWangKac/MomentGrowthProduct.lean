import FengWangKac.MomentGrowthBound

/-!
# Fubini for the ordered collision estimate

The majorant need not be positive. Its negative part is bounded by
a single lower moment in the first variable, so the upper estimate
for its integral also controls its absolute integral.
-/

noncomputable section
open MeasureTheory Real Set Metric

namespace FengWangKac.MomentGrowth

variable {f : Velocity → ℝ} {K : ℝ} {n : ℕ}

def weighted (f : Velocity → ℝ) (g : Velocity → Velocity → ℝ) (p : Velocity × Velocity) :=
  f p.1 * (g p.1 p.2 * f p.2)

theorem Data.product_integrable (h : Data n K f) {g : Velocity → Velocity → ℝ}
    (hg : Measurable (Function.uncurry g)) (hi : ∀ v, Integrable (fun w => g v w * f w))
    {H : Velocity → ℝ} (hH : Integrable (fun v => f v * H v))
    (hb : ∀ v, (∫ w, ‖g v w * f w‖) ≤ H v) :
    Integrable (weighted f g) (volume.prod volume) := by
  have hm : Measurable (weighted f g) :=
    (h.continuous.measurable.comp measurable_fst).mul
      (hg.mul (h.continuous.measurable.comp measurable_snd))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun v => (hi v).const_mul (f v)),?_⟩
  refine hH.mono' hm.aestronglyMeasurable.norm.integral_prod_right' ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [weighted,norm_mul (f v),Real.norm_of_nonneg (h.nonneg v),integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb v) (h.nonneg v)

private theorem major_measurable (n : ℕ) :
    Measurable (Function.uncurry (major n (radius n))) := by
  have hc : Continuous bracket := by unfold bracket; fun_prop
  have hm := hc.measurable
  have hs : Measurable (fun p : Velocity × Velocity =>
      singular (radius n / bracket p.1) (p.1-p.2)) := by
    have he : (fun p : Velocity × Velocity => singular (radius n / bracket p.1) (p.1-p.2)) =
        {p : Velocity × Velocity | ‖p.1-p.2‖ ≤ radius n / bracket p.1}.indicator
          (fun p => (‖p.1-p.2‖ ^ 2)⁻¹) := by
      ext p
      simp [singular,indicator,mem_closedBall]
    rw [he]
    exact Measurable.indicator (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))
  unfold Function.uncurry major
  fun_prop

theorem Data.product_major (h : Data n K f) :
    Integrable (weighted f (major n (radius n))) (volume.prod volume) := by
  apply h.product_integrable (major_measurable _) (fun v => (h.major_bound v).1)
    (H := fun v => bound n K + bracket v ^ (n+1))
  · simp_rw [mul_add,mul_comm (f _) (bracket _ ^ _)]
    exact (h.integrable.mul_const _).add (h.lower_moment (by omega))
  intro v
  obtain ⟨hi,hb⟩ := h.major_bound v
  have hv := bracket_pos v
  refine le_trans (integral_mono hi.norm (hi.add'' (h.integrable.const_mul (bracket v ^ (n+1))))
    ?_) ?_
  · intro w
    dsimp only
    rw [Real.norm_eq_abs,← add_mul]
    have hg : -(bracket v ^ (n+1)) / 4 ≤ major n (radius n) v w := by
      have hs := singular_nonneg (radius n / bracket v) (v-w)
      have hr := radius_pos n
      rw [major,mul_sub]
      linarith only [show 0 ≤ bracket v ^ (n+1) * (2 * ((n:ℝ)+3) *
        (bracket w ^ 2 / radius n + radius n * singular (radius n / bracket v) (v-w)))
        by positivity]
    rw [abs_mul,abs_of_nonneg (h.nonneg w)]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (by
      constructor <;> linarith only [hg,pow_pos hv (n+1)])) (h.nonneg w)
  · rw [integral_add hi (h.integrable.const_mul _),integral_const_mul,h.mass,mul_one]
    exact add_le_add hb le_rfl

end FengWangKac.MomentGrowth
