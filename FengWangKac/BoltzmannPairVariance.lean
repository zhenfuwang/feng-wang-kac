import FengWangKac.BoltzmannPairCovariance

/-! # The second moment of the centered pair sum -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def edges (n : ℕ) := (univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2

@[simp] theorem mem_edges {e : Fin n × Fin n} : e ∈ edges n ↔ e.1 < e.2 := by
  simp [edges]

theorem sum_edges (v : Fin n → Fin n → ℝ) :
    (∑ e ∈ edges n, v e.1 e.2) = pairs v := by
  rw [edges,sum_filter,Fintype.sum_prod_type]
  rfl

def pairSum (H : α × α → ℝ) (X : Fin n → α) := pairs fun i j => H (X i,X j)

def stat (N : ℕ) (H : α × α → ℝ) (X : Fin n → α) :=
  ((N:ℝ)-1)⁻¹ * pairSum H X

omit [IsProbabilityMeasure μ] in
theorem Centered.pairSum_meas (hc : Centered μ H) :
    Measurable (pairSum (n := n) H) := by
  have hm := hc.measurable
  unfold pairSum
  simp_rw [← sum_edges]
  fun_prop

omit [IsProbabilityMeasure μ] in
theorem Centered.stat_meas (hc : Centered μ H) :
    Measurable (stat (n := n) N H) := measurable_const.mul hc.pairSum_meas

theorem Centered.pair_variance (hc : Centered μ H) (hi : MemLp H 2 (μ.prod μ))
    (ha : (∫ z, H z ^ 2 ∂μ.prod μ) ≤ A) (n : ℕ) :
    Integrable (fun X => pairSum H X ^ 2) (law μ n) ∧
    (∫ X, pairSum H X ^ 2 ∂law μ n) ≤ (n:ℝ)^2 * A := by
  have hA := (integral_nonneg (μ := μ.prod μ) (fun z => sq_nonneg (H z))).trans ha
  let u := fun (e : Fin n × Fin n) (X : Fin n → α) => H (X e.1,X e.2)
  obtain ⟨hu,he⟩ := orthogonal_sum (ν := law μ n) (edges n) u
    (fun _ h => hi.comp_measurePreserving (pair_law (mem_edges.mp h).ne μ))
    (fun _ h _ h' hne => hc.pair_covariance hi (mem_edges.mp h) (mem_edges.mp h') hne)
  simp only [pairSum,← sum_edges]
  refine ⟨hu,he.le.trans ?_⟩
  have hb : (edges n).card ≤ n*n := by
    simpa using (card_le_univ (edges n))
  refine (sum_le_sum (g := fun _ => A) (fun e h =>
    (pull_integral (pair_law (mem_edges.mp h).ne μ) hi.integrable_sq).le.trans ha)).trans ?_
  rw [sum_const,nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hA

end FengWangKac.Boltzmann.Sums
