import FengWangKac.BoltzmannDimerMoments

/-! # Conditioning each possible partner in a quadratic moment -/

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

variable (D) (μ) [IsProbabilityMeasure μ]

theorem splitPartners (I : Finset (Fin n)) (x : Velocity)
    {U V : Configuration n → ℝ} {W : Fin n → Configuration n → ℝ}
    (hu : Test U) (hv : Test V) (hw : ∀ i, Test (W i)) :
    (∫ X, (U X + ∑ i ∈ I, D.edge (x,X i) * W i X) * V X ∂law μ n) =
    (∫ X, U X * V X ∂law μ n) + ∑ i ∈ I, ∫ z, D.edge (x,z) *
      (∫ X, W i (Function.update X i z) * V (Function.update X i z) ∂law μ n) ∂μ := by
  have ht (i : Fin n) : Test (fun X : Configuration n => D.edge (x,X i) * W i X * V X) :=
    ((D.edge_test.comp (measurable_const.prodMk (measurable_pi_apply i))).mul (hw i)).mul hv
  simp_rw [add_mul,Finset.sum_mul]
  rw [integral_add ((hu.mul hv).integ _) ((Test.sum I ht).integ _),
    integral_finset_sum I (fun i _ => (ht i).integ _)]
  apply congrArg₂ (· + ·) rfl
  refine sum_congr rfl fun i _ => ?_
  rw [refresh i (ht i)]
  simp_rw [Function.update_self,mul_assoc,integral_const_mul]

theorem marked_test (I : Finset (Fin n)) (x : Velocity) : Test (D.oneRoot I x) :=
  D.one_test I measurable_const measurable_id

theorem mixed_step (I : Finset (Fin n)) (x : Velocity) :
    D.mixed μ I x = D.single x * D.squareMass μ I +
      ∑ i ∈ I, ∫ z, D.edge (x,z) * D.mixed μ (I.erase i) z ∂μ := by
  unfold mixed
  change (∫ X, (D.single x * D.Z I X + ∑ i ∈ I, D.edge (x,X i) * D.Z (I.erase i) X) *
    D.Z I X ∂law μ n) = _
  rw [D.splitPartners μ I x ((Test.const (D.single x)).mul (D.Z_test I))
    (D.Z_test I) (fun i => D.Z_test (I.erase i))]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i hi => ?_)
  · simp_rw [mul_assoc,integral_const_mul,squareMass]
  simp_rw [D.Z_update hi,D.Z_update_out (notMem_erase _ _),mul_comm (D.Z (I.erase i) _)]

theorem separate_step (I : Finset (Fin n)) (x y : Velocity) :
    D.separate μ I x y = D.single x * D.mixed μ I y +
      ∑ i ∈ I, ∫ z, D.edge (x,z) * D.together μ (I.erase i) y z ∂μ := by
  unfold separate
  change (∫ X, (D.single x * D.Z I X + ∑ i ∈ I, D.edge (x,X i) * D.Z (I.erase i) X) *
    D.oneRoot I y X ∂law μ n) = _
  rw [D.splitPartners μ I x ((Test.const (D.single x)).mul (D.Z_test I))
    (D.marked_test I y) (fun i => D.Z_test (I.erase i))]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i hi => ?_)
  · simp_rw [mul_assoc,mul_comm (D.Z I _),integral_const_mul,mixed]
  simp_rw [D.oneRoot_update hi,D.Z_update_out (notMem_erase _ _),
    mul_comm (D.Z (I.erase i) _),together]

theorem together_step (I : Finset (Fin n)) (x y : Velocity) :
    D.together μ I x y = D.single x * D.mixed μ I y + D.edge (x,y) * D.squareMass μ I +
      ∑ i ∈ I, ∫ z, D.edge (x,z) * D.separate μ (I.erase i) z y ∂μ := by
  have ht := (Test.const (D.single x)).mul (D.marked_test I y)
  have hk := (Test.const (D.edge (x,y))).mul (D.Z_test I)
  rw [together]
  unfold twoRoots
  rw [D.splitPartners μ I x (ht.add hk) (D.Z_test I) (fun i => D.marked_test (I.erase i) y)]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i hi => ?_)
  · simp_rw [add_mul]
    rw [integral_add ((ht.mul (D.Z_test I)).integ _) ((hk.mul (D.Z_test I)).integ _)]
    simp_rw [mul_assoc,integral_const_mul,mixed,squareMass]
  simp_rw [D.Z_update hi,D.oneRoot_update_out (notMem_erase _ _),
    mul_comm (D.oneRoot (I.erase i) y _),separate]

end Dimer

end Matching

end FengWangKac.Boltzmann
