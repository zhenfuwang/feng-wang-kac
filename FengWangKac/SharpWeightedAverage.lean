import FengWangKac.LargeNumbersLaw

/-!
# Averaging conditional exponential estimates

Each label may have its own exponent. Normalize the weights by
the actual energy and use Jensen before integrating. A single
entropy inequality then controls the weighted average.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp

variable {N : ℕ} {F P : Configuration N → ℝ}
  {U : Fin N → Configuration N → ℝ} {B : ℝ}

def energyAverage (U : Fin N → Configuration N → ℝ) (V : Configuration N) :=
  ∑ i, bracket (V i)^2 / energy V * U i V

theorem average_jensen (hN : 0 < N) (U : Fin N → Configuration N → ℝ)
    (V : Configuration N) :
    exp (energyAverage U V) ≤ (∑ i, bracket (V i)^2 * exp (U i V)) / N := by
  have hn : (0:ℝ) < N := by positivity
  have he := hn.trans_le (energy_ge_count V)
  let w (i : Fin N) := bracket (V i)^2 / energy V
  have hw (i : Fin N) (_ : i ∈ univ) : 0 ≤ w i := div_nonneg (sq_nonneg _) he.le
  have hs : ∑ i, w i = 1 := by
    unfold w
    rw [← sum_div]
    exact div_self he.ne'
  have hj := convexOn_exp.map_sum_le hw hs (fun i _ => Set.mem_univ (U i V))
  simp only [smul_eq_mul] at hj
  refine hj.trans ?_
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [show w i = _ from rfl,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) hn (energy_ge_count V)

structure ConditionalBound (P : Configuration N → ℝ) (U : Fin N → Configuration N → ℝ)
    (B : ℝ) : Prop where
  measurable : ∀ i, Measurable (U i)
  nonneg : ∀ i V, 0 ≤ U i V
  moment : ∀ i, Integrable (fun V => bracket (V i)^2 * exp (U i V) * P V) ∧
    (∫ V, bracket (V i)^2 * exp (U i V) * P V) ≤ B

theorem ConditionalBound.entropy (h : ConditionalBound P U B)
    (he : EntropyPair F P) (hN : 0 < N) :
    Integrable (fun V => energyAverage U V * F V) ∧
    (∫ V, energyAverage U V * F V) ≤ N * normalizedEntropy F P + B := by
  have hn : (0:ℝ) < N := by positivity
  have hm : Measurable (energyAverage U) := by
    refine measurable_sum _ fun i _ => Measurable.mul ?_ (h.measurable i)
    simp only [bracket_sq]
    exact Measurable.div (by fun_prop) continuous_energy.measurable
  have hp (V : Configuration N) : 0 ≤ energyAverage U V :=
    sum_nonneg fun i _ => mul_nonneg
      (div_nonneg (sq_nonneg _) (hn.le.trans (energy_ge_count V))) (h.nonneg i V)
  let Z (i : Fin N) (V : Configuration N) := bracket (V i)^2 * exp (U i V) * P V
  have hi (i : Fin N) (_ : i ∈ univ) : Integrable (Z i) := (h.moment i).1
  have hz := (integrable_finset_sum _ hi).div_const (N:ℝ)
  have hu : ∀ᵐ V ∂volume, exp (energyAverage U V) * P V ≤ (∑ i, Z i V) / N := by
    filter_upwards [he.pos] with V hv
    refine (mul_le_mul_of_nonneg_right (average_jensen hN U V) hv.le).trans_eq ?_
    rw [div_mul_eq_mul_div, sum_mul]
  have ht : Integrable (fun V => exp (energyAverage U V) * P V) := by
    refine hz.mono' (hm.exp.aestronglyMeasurable.mul he.integrable_right.aestronglyMeasurable) ?_
    filter_upwards [hu,he.pos] with V hv hV
    rwa [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hV.le)]
  have hf := he.integrable_nonneg_test hm hp ht
  refine ⟨hf,(he.donsker_varadhan hN hf ht).trans (add_le_add le_rfl ?_)⟩
  have h₁ : 1 ≤ ∫ V, exp (energyAverage U V) * P V := by
    rw [← he.reference_mass]
    exact integral_mono_ae he.integrable_right ht (he.pos.mono fun V hv =>
      le_mul_of_one_le_left hv.le (one_le_exp (hp V)))
  refine (log_le_sub_one_of_pos (zero_lt_one.trans_le h₁)).trans
    ((sub_le_self _ zero_le_one).trans ((integral_mono_ae ht hz hu).trans ?_))
  rw [integral_div,integral_finset_sum _ hi,div_le_iff₀ hn]
  refine (sum_le_sum fun i _ => (h.moment i).2).trans_eq ?_
  simp [mul_comm]

end FengWangKac.Sharp
