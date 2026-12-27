import FengWangKac.BoltzmannTruncatedWeight

/-! # A common good region under the product law -/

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

def lowEnergySum (g : α → ℝ) (T : ℝ) (I : Finset (Fin n)) (x : Fin n → α) :=
  ∑ i ∈ I, lowWeight g T (x i)^2

def region (g : α → ℝ) (T A : ℝ) (I : Finset (Fin n)) :=
  {x : Fin n → α | lowEnergySum g T I x ≤ 4*A*n}

omit [MeasurableSpace α] in
theorem low_le_full (g : α → ℝ) (T : ℝ) (I : Finset (Fin n)) (x : Fin n → α) :
    lowEnergySum g T I x ≤ lowEnergySum g T univ x :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem PowerWeight.region_meas (h : PowerWeight μ g p A) (T : ℝ) (I : Finset (Fin n)) :
    MeasurableSet (region g T A I) := by
  have hm := h.low_meas T
  apply measurableSet_le _ measurable_const
  unfold lowEnergySum
  fun_prop

theorem PowerWeight.low_sum (h : PowerWeight μ g p A) (T : ℝ) (I : Finset (Fin n)) :
    Expected (law μ n) (lowEnergySum g T I) (A*n) := by
  have hi (i : Fin n) (_ : i ∈ I) :
      Expected (law μ n) (fun x => lowWeight g T (x i)^2) A := by
    refine ⟨(eval_law μ i).integrable_comp_of_integrable (h.low_sq T).integrable,?_⟩
    exact (pull_integral (eval_law μ i) (h.low_sq T).integrable).le.trans (h.low_sq T).le
  refine (Expected.sum (b := fun _ => A)
    (u := fun i (x : Fin n → α) => lowWeight g T (x i)^2) I hi).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show I.card ≤ n by simpa using card_le_univ I))
    (zero_le_one.trans h.bound_one)

theorem PowerWeight.region_probability (h : PowerWeight μ g p A) (hn : 0 < n)
    (T : ℝ) (I : Finset (Fin n)) : 3/4 ≤ (law μ n).real (region g T A I) := by
  have hu := h.low_sum T I
  have hA : 0 < A := zero_lt_one.trans_le h.bound_one
  let G := region g T A I
  have hG : MeasurableSet G := h.region_meas T I
  have he (x : Fin n → α) :
      Gᶜ.indicator (fun _ => 4*A*n) x ≤ lowEnergySum g T I x := by
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      exact sum_nonneg fun _ _ => sq_nonneg _
    rw [Set.indicator_of_mem (Set.mem_compl hx)]
    exact (not_le.mp hx).le
  have hh := (integral_mono ((integrable_const _).indicator hG.compl)
    hu.integrable he).trans hu.le
  rw [integral_indicator hG.compl,setIntegral_const,smul_eq_mul,measureReal_compl hG,
    show (law μ n).real Set.univ = 1 by simp] at hh
  change 3/4 ≤ (law μ n).real G
  apply le_of_mul_le_mul_right _ (show 0 < A*n by positivity)
  linarith only [hh]

end FengWangKac.Boltzmann.Sums
