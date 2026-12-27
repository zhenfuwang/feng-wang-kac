import FengWangKac.BoltzmannSampleSquares

/-! # Exact variance of a sum of independent centered functions -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

theorem independent_product {i j : Fin n} (hij : i ≠ j) {u v : α → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) :
    (∫ X, u (X i) * v (X j) ∂law μ n) = (∫ x, u x ∂μ) * ∫ y, v y ∂μ := by
  have hp := pair_law hij μ
  exact (pull_integral (φ := fun z => u z.1 * v z.2) hp (hu.mul_prod hv)).trans
    (integral_prod_mul u v)

theorem linear_variance (I : Finset (Fin n)) (u : Fin n → α → ℝ)
    (hi : ∀ i ∈ I, MemLp (u i) 2 μ) (hz : ∀ i ∈ I, (∫ z, u i z ∂μ) = 0) :
    Integrable (fun X => (∑ i ∈ I, u i (X i))^2) (law μ n) ∧
      (∫ X, (∑ i ∈ I, u i (X i))^2 ∂law μ n) = ∑ i ∈ I, ∫ z, u i z ^ 2 ∂μ := by
  have h : ∀ i ∈ I, MemLp (fun X => u i (X i)) 2 (law μ n) :=
    fun i h => (hi i h).comp_measurePreserving (eval_law μ i)
  have he (i) (h₁ : i ∈ I) (j) (h₂ : j ∈ I) (hij : i ≠ j) :
      (∫ X, u i (X i) * u j (X j) ∂law μ n) = 0 := by
    rw [independent_product hij ((hi i h₁).integrable (by norm_num))
      ((hi j h₂).integrable (by norm_num)),hz i h₁,zero_mul]
  obtain ⟨ha,hb⟩ := orthogonal_sum (ν := law μ n) I (fun i X => u i (X i)) h he
  exact ⟨ha,hb.trans (sum_congr rfl fun i h₁ =>
    pull_integral (eval_law μ i) (hi i h₁).integrable_sq)⟩

def single (g : α → ℝ) (X : Fin n → α) := ∑ i, g (X i)

omit [IsProbabilityMeasure μ] in
theorem single_meas (hg : Measurable g) :
    Measurable (single (n := n) g) := by
  unfold single
  fun_prop

theorem single_variance (hi : MemLp g 2 μ) (hz : (∫ z, g z ∂μ) = 0)
    (ha : (∫ z, g z ^ 2 ∂μ) ≤ A) (n : ℕ) :
    Integrable (fun X => single g X ^ 2) (law μ n) ∧
    (∫ X, single g X ^ 2 ∂law μ n) ≤ n * A := by
  obtain ⟨hu,he⟩ := linear_variance (univ : Finset (Fin n)) (fun _ => g)
    (fun _ _ => hi) (fun _ _ => hz)
  refine ⟨hu,he.le.trans ?_⟩
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)

end FengWangKac.Boltzmann.Sums
