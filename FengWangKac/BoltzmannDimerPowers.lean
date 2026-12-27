import FengWangKac.BoltzmannDimerSystem

/-! # Iterated pair kernels and the diagonal of their even powers -/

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

variable (D) (μ)

/-- Repeated application of the symmetric kernel. -/
def power (f : Velocity → ℝ) : ℕ → Velocity → ℝ
  | 0 => f
  | j+1 => D.act μ (power f j)

theorem power_zero (f : Velocity → ℝ) : D.power μ f 0 = f := rfl

theorem power_succ (f : Velocity → ℝ) (j : ℕ) :
    D.power μ f (j+1) = D.act μ (D.power μ f j) := rfl

theorem power_nonneg (hf : ∀ z, 0 ≤ f z) (j : ℕ) (x : Velocity) :
    0 ≤ D.power μ f j x := by
  induction j generalizing x with
  | zero => exact hf x
  | succ j ih => exact D.act_nonneg μ ih x

/-- The chain indexed by j consists of j+1 edges. -/
def chain (j : ℕ) (x y : Velocity) := D.power μ (fun z => D.kernel (z,y)) j x

theorem chain_zero (x y : Velocity) : D.chain μ 0 x y = D.kernel (x,y) := rfl

theorem chain_succ (j : ℕ) (x y : Velocity) :
    D.chain μ (j+1) x y = D.act μ (fun z => D.chain μ j z y) x := rfl

theorem chain_nonneg (j : ℕ) (x y : Velocity) : 0 ≤ D.chain μ j x y :=
  D.power_nonneg μ (fun z => D.nonneg (z,y)) j x

variable [IsProbabilityMeasure μ]

theorem power_test (hf : Test f) (j : ℕ) : Test (D.power μ f j) := by
  induction j with
  | zero => exact hf
  | succ j ih => exact D.act_test μ ih

theorem chain_test (j : ℕ) : Test (fun p : Pair => D.chain μ j p.1 p.2) := by
  induction j with
  | zero => exact D.kernel_test
  | succ j ih =>
    have ht : Test (fun q : Pair × Velocity =>
        D.kernel (q.1.1,q.2) * D.chain μ j q.2 q.1.2) :=
      (D.kernel_test.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (ih.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact ht.int μ

theorem power_inner (hf : Test f) (hg : Test g) (i j : ℕ) :
    (∫ z, D.power μ f i z * D.power μ g j z ∂μ) = ∫ z, f z * D.power μ g (i+j) z ∂μ := by
  induction i generalizing j with
  | zero => rw [zero_add,power_zero]
  | succ i ih =>
    rw [power_succ,← D.act_symmetric μ (D.power_test μ hf _) (D.power_test μ hg _),
      ← power_succ,ih,Nat.succ_add,Nat.add_succ]

theorem chain_inner (i j : ℕ) (x y : Velocity) :
    (∫ z, D.chain μ i z x * D.chain μ j z y ∂μ) = D.chain μ (i+j+1) x y := by
  have ht (x : Velocity) : Test (fun z => D.kernel (z,x)) :=
    D.kernel_test.comp (measurable_id.prodMk measurable_const)
  unfold chain
  rw [D.power_inner μ (ht x) (ht y),power_succ,act]
  exact integral_congr_ae (ae_of_all _ fun z => congrArg₂ (· * ·) (D.symmetry (x,z)) rfl)

theorem chain_symm (j : ℕ) (x y : Velocity) : D.chain μ j x y = D.chain μ j y x := by
  cases j with
  | zero => exact D.symmetry (y,x)
  | succ j =>
    rw [← D.chain_inner μ j 0 x y,show j+0+1 = 0+j+1 by omega,
      ← D.chain_inner μ 0 j y x]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

end Dimer

end Matching

end FengWangKac.Boltzmann
