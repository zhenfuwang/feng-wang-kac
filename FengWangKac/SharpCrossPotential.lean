import FengWangKac.SharpCrossNear
import FengWangKac.SharpCrossCut
import FengWangKac.SharpDual

/-! # The near part as a symmetric integral operator -/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace FengWangKac.Sharp.Cross

variable {s : Velocity → ℝ} {c M I d : ℝ}

def nearCost (c M I : ℝ) := I + 2^12 * tailCost c M 12

def localWeight (d : ℝ) (v w : Velocity) :=
  if ‖w-v‖ ≤ 2*d then bracket v^3 * ‖w-v‖⁻¹ else 0

theorem localWeight_nonneg (d : ℝ) (v w : Velocity) : 0 ≤ localWeight d v w := by
  have hv := bracket_pos v
  unfold localWeight
  split <;> positivity

theorem measurable_weight (d : ℝ) :
    Measurable (fun z : Velocity × Velocity => localWeight d z.1 z.2) := by
  unfold localWeight bracket
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) _ measurable_const
  fun_prop

theorem potential (hd : 2*d ≤ 1) (hm : Measurable s) (hs : ∀ w, 0 ≤ s w)
    (hc : 0 < c) (ht : Common.Tail s c M) (hh : Hardy s I) (v : Velocity) :
    Integrable (fun w => localWeight d v w * s w) ∧
    (∫ w, localWeight d v w * s w) ≤ √(2*d) * nearCost c M I := by
  obtain ⟨hi,hb⟩ := tail_moment ht hc hm hs (by decide : 0 < 12)
  obtain ⟨hj,hj'⟩ := hh v
  let W := fun w => √(2*d) * ((‖w-v‖^2)⁻¹ * s w + 2^12 * (bracket w^12 * s w))
  have hk : Integrable W := (hj.add'' (hi.const_mul ((2:ℝ)^12))).const_mul (√(2*d))
  have hu (w) : localWeight d v w * s w ≤ W w := by
    have hf := hs w
    have hv := bracket_pos w
    unfold localWeight W
    split
    · next hw =>
      exact (mul_le_mul_of_nonneg_right (local_kernel hd hw) hf).trans_eq (by ring)
    rw [zero_mul]
    positivity
  have hx : Measurable (localWeight d v) := by
    have h₁ : Measurable (fun w : Velocity => (v,w)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (measurable_weight d).comp h₁
  have hy : Integrable (fun w => localWeight d v w * s w) := by
    refine hk.mono' (hx.mul hm).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (localWeight_nonneg _ _ _) (hs w))]
    exact hu w
  refine ⟨hy,(integral_mono hy hk hu).trans ?_⟩
  unfold W nearCost
  rw [integral_const_mul,integral_add hj (hi.const_mul _),integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hj'
    (mul_le_mul_of_nonneg_left hb (by positivity))) (sqrt_nonneg _)

theorem metric_major (v p : Velocity) : ‖p‖^2 ≤ bracket v^3 * metricSq v p := by
  unfold metricSq weight
  have hx := bracket_pos v
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem near_pair (hd : 0 < d) (v w p q : Velocity) :
    |(1-far d v w) * ⟪p,coulomb (v-w) q⟫_ℝ| ≤
      localWeight d v w * metricSq v p + localWeight d w v * metricSq w q := by
  rcases le_total (2*d) ‖v-w‖ with hw|hw
  · rw [far_one hd hw,sub_self,zero_mul,abs_zero]
    exact add_nonneg (mul_nonneg (localWeight_nonneg _ _ _) (metricSq_nonneg _ _))
      (mul_nonneg (localWeight_nonneg _ _ _) (metricSq_nonneg _ _))
  have hx := far_mem d v w
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hx.1)).trans ?_
  refine (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _)).trans ?_)
  unfold localWeight
  rw [norm_sub_rev w v,if_pos hw,if_pos hw,div_eq_mul_inv]
  have he : ‖p‖ * ‖q‖ ≤ bracket v^3 * metricSq v p + bracket w^3 * metricSq w q := by
    nlinarith only [metric_major v p,metric_major w q,sq_nonneg (‖p‖-‖q‖),
      sq_nonneg ‖p‖,sq_nonneg ‖q‖]
  exact (mul_assoc _ _ _).symm.trans_le
    ((mul_le_mul_of_nonneg_right he (inv_nonneg.mpr (norm_nonneg _))).trans_eq (by ring))

end FengWangKac.Sharp.Cross
