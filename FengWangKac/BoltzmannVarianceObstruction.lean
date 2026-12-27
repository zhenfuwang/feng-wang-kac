import FengWangKac.BoltzmannTwoPoint

/-! # Failure of the uniform conditional mixed variance estimate -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

namespace TwoPoint

variable [MeasurableSingletonClass α] {u v : α}

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem pool_bound (u : α) (x y : Fin n → α) :
    pool (kernel u) (x,y) ≤ 4*(n:ℝ)^2 := by
  refine (sum_le_sum (g := fun _ => ∑ _ : Fin n, (4:ℝ)) fun i _ =>
    sum_le_sum fun j _ => ?_).trans ?_
  · split <;> norm_num [poolEntry]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem mixed_square (huv : u ≠ v) (hN : 2 ≤ N) :
    (∫ Y, (((N:ℝ)-1)⁻¹ * mixed (kernel u) (fun _ => u) Y)^2 ∂law (coin u v) N) = N := by
  have hh : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hs (Y : Fin N → α) :
      ((N:ℝ)-1)⁻¹ * mixed (kernel u) (fun _ => u) Y = ∑ j, bit u (Y j) := by
    rw [mixed,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [mixedRow,rowSum,kernel,show bit u u = 1 by simp [bit],one_mul,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← sub_one_mul,inv_mul_cancel_left₀ (by linarith : (N:ℝ)-1 ≠ 0)]
  simp_rw [hs]
  have hi : MemLp (bit u) 2 (coin u v) :=
    (memLp_two_iff_integrable_sq (bit_meas u).aestronglyMeasurable).mpr
      (by simp only [bit_sq]; exact integrable_const _)
  have he := (linear_variance (univ : Finset (Fin N)) (fun _ => bit u)
    (fun _ _ => hi) (fun _ _ => bit_mean huv)).2
  simpa using he

/-- The full configuration space satisfies the pooled and row bounds with
the same constant 4 for every sample size. At the constant configuration
the conditional mixed variance grows exactly as the sample size. -/
theorem obstruction (huv : u ≠ v) (hN : 2 ≤ N) :
    let μ := coin u v
    let L := kernel u
    Centered μ L ∧
    Integrable (fun z => L z ^ 2) (μ.prod μ) ∧ (∫ z, L z ^ 2 ∂μ.prod μ) ≤ 4 ∧
    (∀ x : Fin N → α, ∑ i, rowSquare μ L (x i) ≤ 4*N) ∧
    (∀ x y : Fin N → α, pool L (x,y) ≤ 4*N^2) ∧
    (∫ Y, (((N:ℝ)-1)⁻¹ * mixed L (fun _ => u) Y)^2 ∂law μ N) = N := by
  refine ⟨centered huv,?_,?_,?_,pool_bound u,mixed_square huv hN⟩
  · simp only [kernel_sq]; exact integrable_const _
  · norm_num
  intro x
  simp [rowSquare]
  linarith only [Nat.cast_nonneg (α := ℝ) N]

end TwoPoint

end FengWangKac.Boltzmann.Sums
