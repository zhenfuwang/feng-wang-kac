import FengWangKac.BoltzmannDimerPowers

/-! # Open paths terminated by singletons and chains of either parity -/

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

def path (s : ℝ) (m : ℕ) (x : Velocity) :=
  ∑ i ∈ range (m+1), s^i * D.power μ D.single i x

def even (s : ℝ) (m : ℕ) (x y : Velocity) :=
  ∑ i ∈ range m, s^(2*i+1) * D.chain μ (2*i+1) x y

def odd (s : ℝ) (m : ℕ) (x y : Velocity) :=
  ∑ i ∈ range (m+1), s^(2*i) * D.chain μ (2*i) x y

theorem path_init (s : ℝ) (x : Velocity) : D.path μ s 0 x = D.single x := by
  simp [path,power_zero]

theorem even_init (s : ℝ) (x y : Velocity) : D.even μ s 0 x y = 0 := by simp [even]

theorem odd_init (s : ℝ) (x y : Velocity) : D.odd μ s 0 x y = D.kernel (x,y) := by
  simp [odd,chain_zero]

theorem path_nonneg (hs : 0 ≤ s) (m : ℕ) (x : Velocity) : 0 ≤ D.path μ s m x :=
  sum_nonneg fun i _ => mul_nonneg (pow_nonneg hs _)
    (D.power_nonneg μ (fun z => (D.positive z).le) i x)

theorem even_nonneg (hs : 0 ≤ s) (m : ℕ) (x y : Velocity) : 0 ≤ D.even μ s m x y :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hs _) (D.chain_nonneg μ _ _ _)

theorem odd_nonneg (hs : 0 ≤ s) (m : ℕ) (x y : Velocity) : 0 ≤ D.odd μ s m x y :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hs _) (D.chain_nonneg μ _ _ _)

theorem path_mono (hs : 0 ≤ s) (m : ℕ) (x : Velocity) :
    D.path μ s m x ≤ D.path μ s (m+1) x := by
  rw [path,path,sum_range_succ _ (m+1)]
  exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hs _)
    (D.power_nonneg μ (fun z => (D.positive z).le) _ _))

variable [IsProbabilityMeasure μ]

theorem path_test (s : ℝ) (m : ℕ) : Test (D.path μ s m) :=
  Test.sum _ fun i => (Test.const (s^i)).mul (D.power_test μ D.single_test i)

theorem even_test (s : ℝ) (m : ℕ) : Test (fun p : Pair => D.even μ s m p.1 p.2) :=
  Test.sum _ fun i => (Test.const (s^(2*i+1))).mul (D.chain_test μ (2*i+1))

theorem odd_test (s : ℝ) (m : ℕ) : Test (fun p : Pair => D.odd μ s m p.1 p.2) :=
  Test.sum _ fun i => (Test.const (s^(2*i))).mul (D.chain_test μ (2*i))

theorem path_step (s : ℝ) (m : ℕ) (x : Velocity) :
    D.path μ s (m+1) x = D.single x + s * D.act μ (D.path μ s m) x := by
  unfold path
  rw [sum_range_succ',D.act_sum μ _ (fun i =>
    (Test.const (s^i)).mul (D.power_test μ D.single_test i)),Finset.mul_sum,pow_zero,
    one_mul,power_zero,add_comm]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)
  rw [D.act_scale,power_succ,pow_succ',mul_assoc]

theorem even_step (s : ℝ) (m : ℕ) (x y : Velocity) :
    D.even μ s (m+1) x y = s * D.act μ (fun z => D.odd μ s m z y) x := by
  have ht (j : ℕ) : Test (fun z => D.chain μ j z y) :=
    (D.chain_test μ j).comp (measurable_id.prodMk measurable_const)
  rw [even]
  unfold odd
  rw [D.act_sum μ _ (fun i => (Test.const (s^(2*i))).mul (ht (2*i))),Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [D.act_scale,chain_succ,pow_succ',mul_assoc]

theorem odd_step (s : ℝ) (m : ℕ) (x y : Velocity) :
    D.odd μ s (m+1) x y = D.kernel (x,y) + s * D.act μ (fun z => D.even μ s m z y) x +
      s^(2*(m+1)) * D.chain μ (2*(m+1)) x y := by
  have ht (j : ℕ) : Test (fun z => D.chain μ j z y) :=
    (D.chain_test μ j).comp (measurable_id.prodMk measurable_const)
  rw [odd,sum_range_succ]
  apply congrArg₂ (· + ·) _ rfl
  unfold even
  rw [sum_range_succ',D.act_sum μ _ (fun i =>
    (Test.const (s^(2*i+1))).mul (ht (2*i+1))),Finset.mul_sum,Nat.mul_zero,pow_zero,one_mul,
    chain_zero,add_comm]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)
  rw [show 2*(i+1) = 2*i+1+1 by omega,D.act_scale,chain_succ,pow_succ',mul_assoc]

theorem odd_symm (s : ℝ) (m : ℕ) (x y : Velocity) :
    D.odd μ s m x y = D.odd μ s m y x :=
  sum_congr rfl fun _ _ => congrArg (fun a => _ * a) (D.chain_symm μ _ _ _)

end Dimer

end Matching

end FengWangKac.Boltzmann
