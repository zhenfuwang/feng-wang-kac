import FengWangKac.BoltzmannMatchingRecursion

/-! # Singleton and pair weights with one or two additional labels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}

/-- Singleton weight and symmetric pair kernel relative to a reference law.
The inverse population factor is included only when an edge is inserted. -/
structure Dimer (N : ℕ) where
  single : Velocity → ℝ
  kernel : Pair → ℝ
  singleMeas : Measurable single
  kernelMeas : Measurable kernel
  positive : ∀ x, 0 < single x
  atMostOne : ∀ x, single x ≤ 1
  nonneg : ∀ p, 0 ≤ kernel p
  symmetry : ∀ p, kernel p.swap = kernel p
  bounded : ∃ K : ℝ, ∀ p, kernel p ≤ K

namespace Dimer

variable (D : Dimer N)

def edge (p : Pair) := (N:ℝ)⁻¹ * D.kernel p

theorem edge_nonneg (p : Pair) : 0 ≤ D.edge p := mul_nonneg (by positivity) (D.nonneg _)

theorem edge_swap (p : Pair) : D.edge p.swap = D.edge p := by
  rw [edge,edge,D.symmetry]

def ratio (p : Pair) := D.edge p / (D.single p.1 * D.single p.2)

theorem ratio_nonneg (p : Pair) : 0 ≤ D.ratio p :=
  div_nonneg (D.edge_nonneg _) (mul_pos (D.positive _) (D.positive _)).le

theorem ratio_swap (p : Pair) : D.ratio p.swap = D.ratio p := by
  rw [ratio,ratio,D.edge_swap,mul_comm (D.single p.1)]
  rfl

theorem link_ratio (X : Configuration n) (i j : Fin n) :
    edgeWeights D.ratio X (link i j) = D.ratio (X i,X j) := by
  rcases le_total i j with h|h
  · simp [link,edgeWeights,min_eq_left h,max_eq_right h]
  simpa only [link,edgeWeights,min_eq_right h,max_eq_left h,Prod.swap_prod_mk] using
    D.ratio_swap (X i,X j)

def singles (I : Finset (Fin n)) (X : Configuration n) := ∏ i ∈ I, D.single (X i)

def Z (I : Finset (Fin n)) (X : Configuration n) :=
  D.singles I X * partition I (edgeWeights D.ratio X)

def oneRoot (I : Finset (Fin n)) (x : Velocity) (X : Configuration n) :=
  D.single x * D.Z I X + ∑ i ∈ I, D.edge (x,X i)*D.Z (I.erase i) X

def twoRoots (I : Finset (Fin n)) (x y : Velocity) (X : Configuration n) :=
  D.single x * D.oneRoot I y X + D.edge (x,y)*D.Z I X +
    ∑ i ∈ I, D.edge (x,X i)*D.oneRoot (I.erase i) y X

theorem Z_pos (I : Finset (Fin n)) (X : Configuration n) : 0 < D.Z I X :=
  mul_pos (prod_pos fun _ _ => D.positive _) (zero_lt_one.trans_le
    (one_le _ (fun _ => D.ratio_nonneg _)))

theorem Z_empty (X : Configuration n) : D.Z ∅ X = 1 := by
  rw [Z,singles,Finset.prod_empty,partition_empty,one_mul]

end Dimer

end Matching

end FengWangKac.Boltzmann
