import FengWangKac.BoltzmannDimerSecondMoment

/-! # Subprobability rows and the energy of a chain under the velocity law -/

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
variable {ι : Type*} [Fintype ι] {J₀ : Set Velocity} {δ₀ : ℝ}

def row (D : Dimer N) (μ : Measure Velocity) := D.act μ (fun _ => 1)

theorem row_nonneg (D : Dimer N) (μ : Measure Velocity) (x : Velocity) :
    0 ≤ D.row μ x := D.act_nonneg μ (fun _ => zero_le_one) _

theorem RowBound.row_le (h : D.RowBound μ) (x : Velocity) : D.row μ x ≤ 1 :=
  (le_add_of_nonneg_left (D.positive x).le).trans (h x)

theorem row_eq (D : Dimer N) (μ : Measure Velocity) (x : Velocity) :
    D.row μ x = ∫ y, D.kernel (x,y) ∂μ := by simp [row,act]

theorem column_eq (D : Dimer N) (μ : Measure Velocity) (x : Velocity) :
    (∫ y, D.kernel (y,x) ∂μ) = D.row μ x := by
  rw [row_eq]
  exact integral_congr_ae (ae_of_all _ fun y => D.symmetry (x,y))

variable [IsProbabilityMeasure μ]

theorem row_test' (D : Dimer N) (μ : Measure Velocity) [IsProbabilityMeasure μ] :
    Test (D.row μ) := D.act_test μ (Test.const 1)

theorem integral_act (D : Dimer N) (μ : Measure Velocity) [IsProbabilityMeasure μ]
    (hf : Test f) : (∫ x, D.act μ f x ∂μ) = ∫ x, D.row μ x * f x ∂μ := by
  simpa only [one_mul,row] using D.act_symmetric μ (Test.const 1) hf

theorem chain_column (D : Dimer N) (μ : Measure Velocity) [IsProbabilityMeasure μ]
    (j : ℕ) (x : Velocity) : Test (fun z => D.chain μ j z x) :=
  (D.chain_test μ j).comp (measurable_id.prodMk measurable_const)

theorem RowBound.chain_mass (h : D.RowBound μ) (j : ℕ) (x : Velocity) :
    (∫ z, D.chain μ j z x ∂μ) ≤ 1 := by
  induction j with
  | zero =>
    simp_rw [chain_zero,D.column_eq μ]
    exact h.row_le x
  | succ j ih =>
    have ht := D.chain_column μ j x
    simp_rw [chain_succ,D.integral_act μ ht]
    refine (integral_mono (((D.row_test' μ).mul ht).integ μ) (ht.integ μ) fun z => ?_).trans ih
    exact mul_le_of_le_one_left (D.chain_nonneg μ _ _ _) (h.row_le _)

theorem RowBound.variance (h : D.RowBound μ) (hf : Test f) (x : Velocity) :
    D.act μ (fun y => (f y - D.act μ f x)^2) x ≤
      D.act μ (fun y => f y ^ 2) x - D.act μ f x ^ 2 := by
  let c := D.act μ f x
  have he : (fun y => (f y - D.act μ f x)^2) =
      fun y => f y ^ 2 + (-2*c)*f y + c^2 * 1 := by funext y; dsimp [c]; ring
  rw [he,D.act_add μ ((hf.pow 2).add ((Test.const _).mul hf)) ((Test.const _).mul (Test.const 1)),
    D.act_add μ (hf.pow 2) ((Test.const _).mul hf),D.act_scale,D.act_scale]
  have hh := mul_le_mul_of_nonneg_left (h.row_le x) (sq_nonneg c)
  unfold row at hh
  dsimp [c] at hh ⊢
  linarith only [hh]

end Dimer

end Matching

end FengWangKac.Boltzmann
