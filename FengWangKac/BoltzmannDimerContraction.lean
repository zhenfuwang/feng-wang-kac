import FengWangKac.BoltzmannDimerCellMass

/-! # Contraction of successive cycle integrals up to the number of cells -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal

namespace Dimer
variable {D : Dimer N}
variable {ι : Type*} [Fintype ι] {J₀ : Set Velocity} {δ₀ : ℝ}

namespace Cells

variable [IsProbabilityMeasure μ] (P : D.Cells μ δ ι)

theorem contract (h : D.RowBound μ) (hd : 0 ≤ δ) (hu : δ ≤ 1) (hf : Test f)
    (hp : ∀ y, 0 ≤ f y) (hi : (∫ y, f y ∂μ) ≤ 1) :
    (∫ x, D.act μ f x ^ 2 ∂μ) ≤ (1-δ/2) * (∫ x, f x ^ 2 ∂μ) +
      δ/2 * ∑ i, (μ.real (P.cell i))⁻¹ * ∫ y in P.cell i, f y ∂μ := by
  have hc := P.loss h hd hf hp hi
  unfold defect at hc
  rw [sum_sub_distrib] at hc
  linarith only [hc,P.row_cost h hu hf]

theorem contract_column (h : D.RowBound μ) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (j : ℕ) (x : Velocity) :
    (∫ z, D.chain μ (j+1) z x ^ 2 ∂μ) ≤
      (1-δ/2) * (∫ z, D.chain μ j z x ^ 2 ∂μ) +
        δ/2 * ∑ i, D.cellMass μ j (P.cell i) x :=
  P.contract h hd hu (D.chain_column μ j x) (fun _ => D.chain_nonneg μ _ _ _)
    (h.chain_mass j x)

include P in
theorem contract_cycle (h : D.RowBound μ) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (j : ℕ) : D.cycle μ (j+1) ≤
      (1-δ/2) * D.cycle μ j + δ/2 * Fintype.card ι := by
  have ht (k : ℕ) : Test (fun x => ∫ z, D.chain μ k z x ^ 2 ∂μ) :=
    (((D.chain_test μ k).comp measurable_swap).pow 2).int μ
  have hi (i : ι) := D.cellMass_test μ j (P.cell_meas i)
  have hb := (Test.const (1-δ/2)).mul (ht j)
  have hc := (Test.const (δ/2)).mul (Test.sum Finset.univ hi)
  rw [D.cycle_square μ,D.cycle_square μ]
  simp_rw [← sq]
  refine (integral_mono ((ht (j+1)).integ μ) ((hb.add hc).integ μ)
    (P.contract_column h hd hu j)).trans ?_
  rw [integral_add (hb.integ μ) (hc.integ μ),integral_const_mul,integral_const_mul,
    integral_finset_sum _ (fun i _ => (hi i).integ μ)]
  refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (sum_le_sum (s := Finset.univ) (fun i _ => h.cellMass_le j (P.cell_meas i))).trans_eq ?_
  simp

end Cells

end Dimer

end Matching

end FengWangKac.Boltzmann
