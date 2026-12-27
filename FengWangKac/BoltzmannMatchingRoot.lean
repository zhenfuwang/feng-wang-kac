import FengWangKac.BoltzmannMatchingDimer

/-! # Exposing and then removing a label in the matching density -/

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

variable (D)

theorem singles_insert (hi : i ∉ I) (X : Configuration n) :
    D.singles (insert i I) X = D.single (X i) * D.singles I X := by
  rw [singles,singles,prod_insert hi]

theorem singles_erase (hi : i ∈ I) (X : Configuration n) :
    D.singles I X = D.single (X i) * D.singles (I.erase i) X := by
  rw [singles,singles,mul_prod_erase _ (fun j => D.single (X j)) hi]

theorem Z_insert (hi : i ∉ I) (X : Configuration n) :
    D.Z (insert i I) X = D.oneRoot I (X i) X := by
  rw [Z,D.singles_insert hi,partition_insert hi,mul_add,Finset.mul_sum,oneRoot,Z,
    mul_assoc (D.single (X i))]
  apply congrArg₂ (· + ·) rfl
  refine sum_congr rfl (fun j hj => ?_)
  rw [D.link_ratio,D.singles_erase hj,Z]
  change _ * (D.edge (X i,X j)/(D.single (X i)*D.single (X j)) * _) = _
  have hp := D.positive (X i)
  have hq := D.positive (X j)
  field_simp

theorem oneRoot_insert (hi : i ∉ I) (x : Velocity) (X : Configuration n) :
    D.oneRoot (insert i I) x X = D.twoRoots I x (X i) X := by
  rw [oneRoot,D.Z_insert hi,sum_insert hi,erase_insert hi,← add_assoc,twoRoots]
  apply congrArg₂ (· + ·) rfl
  refine sum_congr rfl (fun j hj => ?_)
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  rw [erase_insert_of_ne hij,D.Z_insert (fun h => hi (mem_of_mem_erase h))]

theorem Z_erase (hi : i ∈ I) (X : Configuration n) : D.Z I X = D.oneRoot (I.erase i) (X i) X := by
  simpa only [insert_erase hi] using D.Z_insert (I := I.erase i) (notMem_erase i I) X

theorem oneRoot_erase (hi : i ∈ I) (x : Velocity) (X : Configuration n) :
    D.oneRoot I x X = D.twoRoots (I.erase i) x (X i) X := by
  simpa only [insert_erase hi] using D.oneRoot_insert (I := I.erase i) (notMem_erase i I) x X

theorem Z_congr (he : ∀ i ∈ I, X i = Y i) : D.Z I X = D.Z I Y := by
  unfold Z singles partition
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => congrArg D.single (he i hi)) ?_
  refine sum_congr rfl fun M hM => prod_congr rfl fun e he' => ?_
  have hh := (mem_family.mp hM).inside e he'
  rw [edgeWeights,edgeWeights,he _ (hh (by simp [ends] : e.1 ∈ ends e)),
    he _ (hh (by simp [ends] : e.2 ∈ ends e))]

theorem oneRoot_congr (he : ∀ i ∈ I, X i = Y i) (x : Velocity) :
    D.oneRoot I x X = D.oneRoot I x Y := by
  rw [oneRoot,oneRoot,D.Z_congr he]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i hi => ?_)
  rw [he i hi,D.Z_congr (fun _ hj => he _ (mem_of_mem_erase hj))]

end Dimer

end Matching

end FengWangKac.Boltzmann
