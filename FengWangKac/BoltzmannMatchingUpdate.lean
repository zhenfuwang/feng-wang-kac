import FengWangKac.BoltzmannMatchingRoot
import FengWangKac.SharpRosenthalTest

/-! # Changes of a single label and integration over its new velocity -/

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

theorem Z_update_out (hi : i ∉ I) (z : Velocity) (X : Configuration n) :
    D.Z I (Function.update X i z) = D.Z I X :=
  D.Z_congr fun j hj => Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _

theorem oneRoot_update_out (hi : i ∉ I) (x z : Velocity) (X : Configuration n) :
    D.oneRoot I x (Function.update X i z) = D.oneRoot I x X :=
  D.oneRoot_congr (fun j hj => Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _) x

theorem Z_update (hi : i ∈ I) (z : Velocity) (X : Configuration n) :
    D.Z I (Function.update X i z) = D.oneRoot (I.erase i) z X := by
  rw [D.Z_erase hi,Function.update_self,D.oneRoot_update_out (notMem_erase _ _)]

theorem twoRoots_congr (he : ∀ i ∈ I, X i = Y i) (x y : Velocity) :
    D.twoRoots I x y X = D.twoRoots I x y Y := by
  rw [twoRoots,twoRoots,D.oneRoot_congr he,D.Z_congr he]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i hi => ?_)
  rw [he i hi,D.oneRoot_congr (fun _ hj => he _ (mem_of_mem_erase hj))]

theorem oneRoot_update (hi : i ∈ I) (x z : Velocity) (X : Configuration n) :
    D.oneRoot I x (Function.update X i z) = D.twoRoots (I.erase i) x z X := by
  rw [D.oneRoot_erase hi,Function.update_self]
  exact D.twoRoots_congr (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _) _ _

theorem refresh [IsProbabilityMeasure μ] (i : Fin n) {F : Configuration n → ℝ}
    (hf : Test F) :
    (∫ X, F X ∂law μ n) = ∫ z, ∫ X, F (Function.update X i z) ∂law μ n ∂μ := by
  rw [integral_refresh i (hf.integ _) hf.meas]
  exact integral_integral_swap ((hf.comp (show Measurable (fun q : Configuration n × Velocity =>
    Function.update q.1 i q.2) from measurable_update')).integ _)

end Dimer

end Matching

end FengWangKac.Boltzmann
