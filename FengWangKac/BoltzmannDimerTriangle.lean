import FengWangKac.BoltzmannDimerMarkedBounds

/-! # Counting all possible cuts of a path with given total length -/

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

theorem count_cuts (m : ℕ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i ∈ range (m+1), ∑ j ∈ range (m+1), a (i+j)) ≤
      ∑ k ∈ range (2*m+1), ((k:ℝ)+1) * a k := by
  classical
  let S := (range (m+1)).product (range (m+1))
  let T := (range (2*m+1)).sigma (fun k => range (k+1))
  let e : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1+p.2,p.1⟩
  have hi : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have hf := congrArg Sigma.fst h
    have hs := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) h
    change i+j = k+l at hf
    change i = k at hs
    exact Prod.ext hs (show j = l by omega)
  have hs : S.image e ⊆ T := by
    intro p hp
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
    have hi' : i < m + 1 := Finset.mem_range.mp hi
    have hj' : j < m + 1 := Finset.mem_range.mp hj
    simp only [T,e,mem_sigma,Finset.mem_range]
    omega
  calc
    _ = ∑ p ∈ S.image e, a p.1 := by
      rw [sum_image hi.injOn]
      exact (sum_product (range (m+1)) (range (m+1))
        (fun p : ℕ × ℕ => a (p.1+p.2))).symm
    _ ≤ ∑ p ∈ T, a p.1 := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => ha _
    _ = _ := by
      unfold T
      rw [sum_sigma]
      simp [nsmul_eq_mul]

variable (D) (μ)

def pathMass (j : ℕ) := ∫ x, D.single x * D.power μ D.single j x ∂μ

theorem pathMass_nonneg (j : ℕ) : 0 ≤ D.pathMass μ j :=
  integral_nonneg fun _ => mul_nonneg (D.positive _).le
    (D.power_nonneg μ (fun z => (D.positive z).le) _ _)

variable [IsProbabilityMeasure μ]

theorem path_product (s : ℝ) (m : ℕ) (f : Velocity → ℝ) (hf : Test f) :
    (∫ x, D.path μ s m x * f x ∂μ) =
      ∑ i ∈ range (m+1), s^i * ∫ x, D.power μ D.single i x * f x ∂μ := by
  simp_rw [path,Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun i _ =>
    (((D.power_test μ D.single_test i).mul hf).integ μ).const_mul (s^i))]
  simp_rw [integral_const_mul]

theorem path_square (hs : 0 ≤ s) (m : ℕ) :
    (∫ x, D.path μ s m x * D.path μ s m x ∂μ) ≤
      ∑ k ∈ range (2*m+1), ((k:ℝ)+1) * (s^k * D.pathMass μ k) := by
  refine le_trans (le_of_eq ?_) (count_cuts m (fun k => s^k * D.pathMass μ k)
    (fun k => mul_nonneg (pow_nonneg hs _) (D.pathMass_nonneg μ k)))
  rw [D.path_product μ s m _ (D.path_test μ s m)]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_comm (D.power μ D.single i _) (D.path μ s m _)]
  rw [D.path_product μ s m _ (D.power_test μ D.single_test i),Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [D.power_inner μ D.single_test D.single_test,Nat.add_comm j i,
    pow_add,← mul_assoc,pathMass]

end Dimer

end Matching

end FengWangKac.Boltzmann
