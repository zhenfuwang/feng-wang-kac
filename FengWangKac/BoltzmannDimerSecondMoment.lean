import FengWangKac.BoltzmannDimerWeight

/-! # A finite cycle bound for the second moment after forgetting the matching -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal

namespace Dimer
variable {D : Dimer N}

/-- The missing row mass covers termination by a singleton. -/
def RowBound (D : Dimer N) (μ : Measure Velocity) :=
  ∀ x, D.single x + D.act μ (fun _ => 1) x ≤ 1

variable [IsProbabilityMeasure μ]

theorem RowBound.path_le (h : D.RowBound μ) (m : ℕ) (x : Velocity) :
    D.path μ 1 m x ≤ 1 := by
  induction m generalizing x with
  | zero => rw [D.path_init μ]; exact D.atMostOne x
  | succ m ih =>
    rw [D.path_step μ,one_mul]
    exact (add_le_add (le_refl _) (D.act_mono μ (D.path_test μ _ _) (Test.const 1) ih x)).trans
      (h x)

theorem RowBound.paths_le (h : D.RowBound μ) (m : ℕ) :
    D.paths μ m 1 ≤ ∫ x, D.single x ∂μ := by
  have he : D.paths μ m 1 = ∫ x, D.path μ 1 (2*m) x * D.single x ∂μ := by
    rw [D.path_product μ _ _ _ D.single_test]
    unfold paths pathMass
    simp_rw [one_pow,one_mul,mul_comm (D.single _)]
  rw [he]
  refine integral_mono (((D.path_test μ _ _).mul D.single_test).integ μ)
    (D.single_test.integ μ) fun x => ?_
  exact mul_le_of_le_one_left (D.positive x).le (h.path_le _ _)

theorem penalty_mono (D : Dimer N) (μ : Measure Velocity) {i j : ℕ} (h : i ≤ j) :
    D.penalty μ i ≤ D.penalty μ j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun k _ _ =>
    div_nonneg (D.cycle_nonneg μ k) (by positivity)

theorem RowBound.mass_bound (h : D.RowBound μ) (hN : 0 < N)
    (ht : (∫ x, D.single x ∂μ) ≤ 1 - τ) :
    D.mA μ N ≤ exp (1 + log N + D.penalty μ N - N * τ) := by
  have he := D.seriesA_log μ hN (N-1)
  rw [Nat.sub_add_cancel hN] at he
  have hp := mul_le_mul_of_nonneg_left ((h.paths_le (N-1)).trans ht) (Nat.cast_nonneg N)
  have hc := D.penalty_mono μ (Nat.sub_le N 1)
  refine (coefficient_bound hN (D.mA_nonneg μ)).trans (exp_le_exp.mpr ?_)
  change log (D.seriesA μ 1 N) - _ + _ + _ ≤ _
  linarith only [he,hp,hc]

def reference (D : Dimer N) (τ : ℝ) (X : Configuration N) := exp (N * τ / 2) * D.Z univ X

theorem reference_test (D : Dimer N) (τ : ℝ) : Test (D.reference τ) :=
  (Test.const _).mul (D.Z_test _)

theorem reference_pos (D : Dimer N) (τ : ℝ) (X : Configuration N) : 0 < D.reference τ X :=
  mul_pos (exp_pos _) (D.Z_pos _ _)

theorem RowBound.second_moment (h : D.RowBound μ) (hN : 0 < N)
    (ht : (∫ x, D.single x ∂μ) ≤ 1 - τ) :
    (∫ X, (D.reference τ X)^2 ∂law μ N) ≤ exp (1 + log N + D.penalty μ N) := by
  have e (X : Configuration N) : D.reference τ X ^ 2 =
      exp (N * τ) * (D.Z univ X * D.Z univ X) := by
    rw [reference,mul_pow,← exp_nat_mul,sq (D.Z _ X)]
    push_cast
    ring_nf
  simp_rw [e,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h.mass_bound hN ht) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,add_sub_cancel]

end Dimer

end Matching

end FengWangKac.Boltzmann
