import FengWangKac.BoltzmannDimerPopulation

/-! # Coefficient equations for the exponential generating functions -/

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

theorem mA_nonneg (m : ℕ) : 0 ≤ D.mA μ m := D.squareMass_nonneg μ _
theorem mB_nonneg (m : ℕ) (x : Velocity) : 0 ≤ D.mB μ m x := D.mixed_nonneg μ _ _
theorem mC_nonneg (m : ℕ) (x y : Velocity) : 0 ≤ D.mC μ m x y := D.separate_nonneg μ _ _ _
theorem mD_nonneg (m : ℕ) (x y : Velocity) : 0 ≤ D.mD μ m x y := D.together_nonneg μ _ _ _

variable [IsProbabilityMeasure μ]

theorem mA_zero : D.mA μ 0 = 1 := by simp [mA,D.squareMass_empty μ]

theorem mA_step (m : ℕ) : D.mA μ (m+1) = ∫ z, D.mC μ m z z ∂μ := by
  have hi : (0 : Fin (m+1)) ∈ Finset.univ := Finset.mem_univ _
  rw [mA,D.squareMass_erase μ hi]
  have he : ((univ : Finset (Fin (m+1))).erase 0).card = m := by
    rw [card_erase_of_mem hi]
    simp
  simp_rw [(D.bySize μ m).both _ he]

theorem mB_step (m : ℕ) (x : Velocity) :
    D.mB μ m x = D.single x * D.mA μ m + m * (N:ℝ)⁻¹ * D.act μ (D.mB μ (m-1)) x := by
  rw [mB,D.mixed_step μ]
  apply congrArg₂ (· + ·) rfl
  refine D.collect μ _ (by simp) x _ _ fun i hi z => ?_
  exact (D.bySize μ _).left _ (by rw [card_erase_of_mem hi]; simp) z

theorem mC_step (m : ℕ) (x y : Velocity) :
    D.mC μ m x y = D.single x * D.mB μ m y +
      m * (N:ℝ)⁻¹ * D.act μ (fun z => D.mD μ (m-1) y z) x := by
  rw [mC,D.separate_step μ]
  apply congrArg₂ (· + ·) rfl
  refine D.collect μ _ (by simp) x _ _ fun i hi z => ?_
  exact (D.bySize μ _).same _ (by rw [card_erase_of_mem hi]; simp) y z

theorem mD_step (m : ℕ) (x y : Velocity) :
    D.mD μ m x y = D.single x * D.mB μ m y + D.edge (x,y) * D.mA μ m +
      m * (N:ℝ)⁻¹ * D.act μ (fun z => D.mC μ (m-1) z y) x := by
  rw [mD,D.together_step μ]
  apply congrArg₂ (· + ·) rfl
  refine D.collect μ _ (by simp) x _ _ fun i hi z => ?_
  exact (D.bySize μ _).both _ (by rw [card_erase_of_mem hi]; simp) z y

theorem mB_test (m : ℕ) : Test (D.mB μ m) := D.mixed_test μ _
theorem mC_test (m : ℕ) : Test (fun p : Pair => D.mC μ m p.1 p.2) := D.separate_test μ _
theorem mD_test (m : ℕ) : Test (fun p : Pair => D.mD μ m p.1 p.2) := D.together_test μ _

end Dimer

end Matching

end FengWangKac.Boltzmann
