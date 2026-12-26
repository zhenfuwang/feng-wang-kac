import FengWangKac.ShortPairGradient
import FengWangKac.ShortPairWeight

/-!
# Weighted score control of the smoothed gradient

We test each difference of the smoothed gradient with an arbitrary
nonnegative scalar. This allows us to choose the inverse separation
only after fixing the observation pair. The resulting cost is continuous
in the observation velocity for each fixed scalar.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortPair

open ShortHeat

variable {s T c q G : ℝ} {f : Velocity → ℝ}

def charge (f : Velocity → ℝ) (s T c q : ℝ) (x : Velocity) :=
  c * budget f s x + weightConstant T / c / s * q^2 * bracket x ^ 4

theorem budget_nonneg (f : Velocity → ℝ) (hs : 0 < s) (x : Velocity) :
    0 ≤ budget f s x :=
  integral_nonneg fun _ => mul_nonneg (kernel_pos hs _).le (by positivity)

theorem charge_pos (f : Velocity → ℝ) (hc : 0 < c) (hs : 0 < s) (ht : s ≤ T)
    (hq : 0 < q) (x : Velocity) : 0 < charge f s T c q x := by
  have := weightConstant_pos (hs.trans_le ht)
  have := bracket_pos x
  exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (budget_nonneg f hs x)) (by positivity)

namespace Data

private theorem square_bound (h : Data f G) (y : Velocity) :
    ‖‖logGradient f y‖ ^ 2 / bracket y ^ 4‖ ≤ G ^ 2 := by
  have hc := bracket_pos y
  rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (h.bound y) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (bracket_ge_one _) (by decide)) (sq_nonneg _)

private theorem square_continuous (h : Data f G) :
    Continuous (fun y => ‖logGradient f y‖ ^ 2 / bracket y ^ 4) :=
  (h.continuous.norm.pow 2).div (by unfold bracket; fun_prop)
    fun y => (pow_pos (bracket_pos y) _).ne'

theorem budget_int (h : Data f G) (hs : 0 < s) (x : Velocity) :
    Integrable (fun y => kernel s (x-y) * (‖logGradient f y‖^2 / bracket y^4)) := by
  simpa only [mul_comm] using (kernel_integrable_shift hs x).bdd_mul h.square_continuous.aestronglyMeasurable
    ⟨G^2,h.square_bound⟩

theorem budget_continuous (h : Data f G) (hs : 0 < s) : Continuous (budget f s) := by
  unfold budget
  simp_rw [show flow (fun y => ‖logGradient f y‖^2 / bracket y^4) s =
    fun x => ∫ z, kernel s z * (‖logGradient f (x-z)‖^2 / bracket (x-z)^4) from
      funext (flow_shift _ _)]
  apply continuous_of_dominated (bound := fun z => kernel s z * G^2)
  · exact fun x => ((kernel_continuous s).mul
      (h.square_continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro x
    filter_upwards with z
    rw [norm_mul,Real.norm_of_nonneg (kernel_pos hs z).le]
    exact mul_le_mul_of_nonneg_left (h.square_bound _) (kernel_pos hs z).le
  · exact (kernel_integrable hs).mul_const _
  · exact ae_of_all _ fun z => continuous_const.mul
      (h.square_continuous.comp (continuous_id.sub continuous_const))

theorem charge_continuous (h : Data f G) (hs : 0 < s) :
    Continuous (charge f s T c q) :=
  (continuous_const.mul (h.budget_continuous hs)).add
    (continuous_const.mul (by unfold bracket; fun_prop))

private def cost (f : Velocity → ℝ) (s T c q : ℝ) (x y : Velocity) :=
  c * (kernel s (x-y) * (‖logGradient f y‖ ^ 2 / bracket y ^ 4)) +
    (weightConstant T / c / s * q ^ 2 * bracket x ^ 4) * kernel (2*s) (x-y)

private theorem cost_int (h : Data f G) (hs : 0 < s) (x : Velocity) :
    Integrable (cost f s T c q x) :=
  ((h.budget_int hs x).const_mul c).add
    ((kernel_integrable_shift (mul_pos zero_lt_two hs) x).const_mul _)

private theorem integral_cost (h : Data f G) (hs : 0 < s) (x : Velocity) :
    (∫ y, cost f s T c q x y) = charge f s T c q x := by
  unfold cost charge budget flow
  rw [integral_add ((h.budget_int hs x).const_mul c)
    ((kernel_integrable_shift (mul_pos zero_lt_two hs) x).const_mul _),
    integral_const_mul,integral_const_mul,kernel_shift (mul_pos zero_lt_two hs),mul_one]

theorem gradient_difference (h : Data f G) (hc : 0 < c)
    (hs : 0 < s) (ht : s ≤ T) (hq : 0 ≤ q) (x z : Velocity) :
    q * ‖gradient (potential f s) x - gradient (potential f s) z‖ ≤
      (charge f s T c q x + charge f s T c q z) * ‖x-z‖ := by
  rw [h.potential_gradient hs,h.potential_gradient hs,
    ← integral_sub (h.score_int hs x) (h.score_int hs z),
    ← Real.norm_of_nonneg hq,← norm_smul,← integral_smul]
  have ix := h.cost_int (T := T) (c := c) (q := q) hs x
  have iz := h.cost_int (T := T) (c := c) (q := q) hs z
  refine (norm_integral_le_of_norm_le ((ix.add iz).mul_const ‖x-z‖) ?_).trans_eq ?_
  · filter_upwards with y
    rw [← sub_smul,norm_smul,norm_smul,Real.norm_of_nonneg hq,Real.norm_eq_abs,Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (kernel_difference hs x z y) (norm_nonneg _)) hq).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (add_le_add (kernel_young hc hs ht x y q ‖logGradient f y‖)
        (kernel_young hc hs ht z y q ‖logGradient f y‖)) (norm_nonneg _))
    exact le_of_eq (by ring)
  · simp only [Pi.add_apply]
    rw [integral_mul_const,integral_add ix iz,h.integral_cost hs,h.integral_cost hs,Real.norm_of_nonneg hq]

end Data

end FengWangKac.ShortPair
