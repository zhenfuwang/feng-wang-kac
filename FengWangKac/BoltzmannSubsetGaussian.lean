import FengWangKac.BoltzmannLaplaceMoment
import FengWangKac.BoltzmannLaplacePropagation
import Mathlib.MeasureTheory.Integral.Pi

/-! # Gaussian averaging on arbitrary subsets of particle labels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure (Configuration n)} {I : Finset (Fin n)}
open Sums Sharp.Rosenthal Finset

def masked (I : Finset (Fin n)) (Ξ : Configuration n) : Configuration n :=
  fun i => if i ∈ I then Ξ i else 0

theorem continuous_masked (I : Finset (Fin n)) : Continuous (masked I) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ I
  · simp only [masked,if_pos hi]
    exact continuous_apply i
  simp only [masked,if_neg hi]
  exact continuous_const

def partialEnergy (I : Finset (Fin n)) (V : Configuration n) := ∑ i ∈ I, ‖V i‖^2

theorem mask_energy (I : Finset (Fin n)) (V : Configuration n) :
    totalKinetic (masked I V) = partialEnergy I V := by
  change (∑ i, ‖masked I V i‖^2) = _
  rw [← sum_subset (subset_univ I) (fun i _ hi => by simp [masked,hi])]
  exact sum_congr rfl fun i hi => by simp [masked,hi]

theorem mask_dot (I : Finset (Fin n)) (V Ξ : Configuration n) :
    configDot V (masked I Ξ) = ∑ i ∈ I, ⟪V i,Ξ i⟫_ℝ := by
  unfold configDot
  rw [← sum_subset (subset_univ I) (fun i _ hi => by simp [masked,hi])]
  exact sum_congr rfl fun i hi => by simp [masked,hi]

theorem partial_product [IsProbabilityMeasure μ] (I : Finset (Fin n)) (u : Fin n → Velocity → ℝ) :
    (∫ X, ∏ i ∈ I, u i (X i) ∂law μ n) = ∏ i ∈ I, ∫ v, u i v ∂μ := by
  let v := fun (i : Fin n) (y : Velocity) => if i ∈ I then u i y else 1
  have he (X : Configuration n) : (∏ i ∈ I, u i (X i)) = ∏ i, v i (X i) := by
    rw [← prod_subset (subset_univ I) (fun i _ hi => by simp [v,hi])]
    exact prod_congr rfl fun i hi => by simp [v,hi]
  simp_rw [he]
  rw [law,integral_fintype_prod_eq_prod v,← prod_subset (subset_univ I)
    (fun i _ hi => by simp [v,hi])]
  exact prod_congr rfl fun i hi => by simp [v,hi]

theorem gaussian_mask (hs : 0 < s) (I : Finset (Fin n)) (V : Configuration n) :
    (∫ Ξ, laplaceTest (masked I Ξ) V
      ∂law ((thermal_density (by positivity : 0 < 2*s) 0).law : Measure Velocity) n) =
    exp (s*partialEnergy I V) := by
  simp only [laplaceTest,mask_dot,exp_sum]
  rw [partial_product I (fun i ξ => exp ⟪V i,ξ⟫_ℝ)]
  simp only [gaussian_average hs,partialEnergy,mul_sum,exp_sum]

end FengWangKac.Boltzmann
