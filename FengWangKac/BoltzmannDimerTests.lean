import FengWangKac.BoltzmannMatchingUpdate

/-! # Bounded measurable matching weights without a uniform singleton floor -/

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

variable {Ω : Type*} [MeasurableSpace Ω]
variable {V : Ω → Configuration n} {a' b' : Ω → Velocity}

theorem sum_test {ι : Type*} {F : ι → Ω → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Test (F i)) : Test (fun q => ∑ i ∈ s, F i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Test.const (α := Ω) 0)
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i t)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

variable (D)

theorem single_test : Test D.single :=
  ⟨D.singleMeas,1,fun x => (abs_of_pos (D.positive x)).trans_le (D.atMostOne x)⟩

theorem kernel_test : Test D.kernel := by
  obtain ⟨C,hC⟩ := D.bounded
  exact ⟨D.kernelMeas,C,fun p => (abs_of_nonneg (D.nonneg p)).trans_le (hC p)⟩

theorem edge_test : Test D.edge := (Test.const _).mul D.kernel_test

theorem Z_test (I : Finset (Fin n)) : Test (D.Z I) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with he|⟨i,hi⟩
    · subst I
      simpa only [show D.Z (∅ : Finset (Fin n)) = fun _ => 1 from funext D.Z_empty]
        using (Test.const (α := Configuration n) 1)
    have hs := erase_ssubset hi
    have he : D.Z I = fun X => D.oneRoot (I.erase i) (X i) X := funext (D.Z_erase hi)
    rw [he]
    unfold oneRoot
    refine ((D.single_test.comp (measurable_pi_apply i)).mul (ih _ hs)).add ?_
    exact sum_test _ fun j _ =>
      (D.edge_test.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).mul
        (ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) hs))

theorem one_test (I : Finset (Fin n)) (ha : Measurable a') (hv : Measurable V) :
    Test (fun q => D.oneRoot I (a' q) (V q)) := by
  refine ((D.single_test.comp ha).mul ((D.Z_test I).comp hv)).add ?_
  exact sum_test _ fun i _ =>
    (D.edge_test.comp (ha.prodMk ((measurable_pi_apply i).comp hv))).mul
      ((D.Z_test (I.erase i)).comp hv)

theorem two_test (I : Finset (Fin n)) (ha : Measurable a') (hb : Measurable b')
    (hv : Measurable V) : Test (fun q => D.twoRoots I (a' q) (b' q) (V q)) := by
  refine (((D.single_test.comp ha).mul (D.one_test I hb hv)).add
    ((D.edge_test.comp (ha.prodMk hb)).mul ((D.Z_test I).comp hv))).add ?_
  exact sum_test _ fun i _ =>
    (D.edge_test.comp (ha.prodMk ((measurable_pi_apply i).comp hv))).mul
      (D.one_test (I.erase i) hb hv)

end Dimer

end Matching

end FengWangKac.Boltzmann
