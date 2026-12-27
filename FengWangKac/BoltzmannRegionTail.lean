import FengWangKac.BoltzmannLowRegion
import FengWangKac.BoltzmannJointProduct

/-! # Exponential tail for the retained sum of squares under dependent laws -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}
variable {ν : Measure (Fin n → α)} [IsProbabilityMeasure ν]
variable {U V W : (Fin n → α) → ℝ} {I : Finset (Fin n)}
variable {T R L K : ℝ}

omit [IsProbabilityMeasure μ] in
theorem PowerWeight.low_exp (h : PowerWeight μ g p A) (hT : 0 < T) (x : α) :
    exp ((T^2)⁻¹*lowWeight g T x ^ 2 / 2) ≤ 1 + (T^2)⁻¹*g x^p := by
  have hk : lowWeight g T x ≤ T := by unfold lowWeight; split <;> linarith
  have hv : (T^2)⁻¹*lowWeight g T x ^ 2 ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity),mul_one]
    exact pow_le_pow_left₀ (h.low_bound T x).1 hk 2
  refine (exp_half (by positivity) hv).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (h.low_bound T x).1 (h.low_bound T x).2 _).trans (h.sq_le x)) (by positivity)

omit [IsProbabilityMeasure μ] in
theorem PowerWeight.sum_exp (h : PowerWeight μ g p A) (hT : 0 < T) (x : Fin n → α) :
    exp ((T^2)⁻¹ * lowEnergySum g T univ x / 2) ≤ ∏ i, (1 + (T^2)⁻¹*g (x i)^p) := by
  unfold lowEnergySum
  rw [mul_sum,sum_div,exp_sum]
  exact prod_le_prod (fun _ _ => (exp_pos _).le) (fun _ _ => h.low_exp hT _)

omit [IsProbabilityMeasure ν] in
theorem Joint.region_tail (hj : Joint ν g p A) (h : PowerWeight μ g p A) (hT : 0 < T) :
    Expected ν ((region g T A univ)ᶜ.indicator (fun _ => 1))
      (exp (-(n:ℝ) / T^2)) := by
  let G : Set (Fin n → α) := region g T A univ
  let t := (T^2)⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have hp := hj.product (zero_le_one.trans h.bound_one) ht
  have hm := (h.region_meas T (univ : Finset (Fin n))).compl
  have hb := hp.scale (exp_pos (-2*A*n*t)).le
  refine (hb.mono (measurable_const.indicator hm)
    (Set.indicator_nonneg (fun _ _ => zero_le_one)) ?_).trans ?_
  · intro x
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sum_exp hT x) (exp_pos _).le)
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      positivity
    rw [Set.indicator_of_mem (Set.mem_compl hx),← exp_add]
    have hh : 4*A*n < lowEnergySum g T univ x := not_le.mp hx
    apply one_le_exp
    change 0 ≤ -2*A*n*t + t * lowEnergySum g T univ x / 2
    linarith only [mul_le_mul_of_nonneg_right hh.le ht]
  · rw [← exp_add,exp_le_exp,div_eq_mul_inv]
    change -2*A*n*t + n*(t*A) ≤ -(n:ℝ)*t
    linarith only [mul_le_mul_of_nonneg_right h.bound_one
      (show 0 ≤ (n:ℝ)*t by positivity)]

end FengWangKac.Boltzmann.Sums
