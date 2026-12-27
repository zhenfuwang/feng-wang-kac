import FengWangKac.BoltzmannDimerAction

/-! # Finite exponential generating polynomials and the shift of population size -/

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

def weight (N : ℕ) (s : ℝ) (j : ℕ) := ((N:ℝ)*s)^j / j.factorial

def egf (N : ℕ) (s : ℝ) (m : ℕ) (a : ℕ → ℝ) :=
  ∑ j ∈ range (m+1), weight N s j * a j

theorem weight_zero (N : ℕ) (s : ℝ) : weight N s 0 = 1 := by simp [weight]

theorem weight_nonneg (N : ℕ) (hs : 0 ≤ s) (j : ℕ) : 0 ≤ weight N s j := by
  unfold weight
  positivity

theorem weight_shift (hN : 0 < N) (s : ℝ) (j : ℕ) :
    weight N s (j+1) * ((↑(j+1 : ℕ) : ℝ) * (N:ℝ)⁻¹) = s * weight N s j := by
  rw [weight,weight,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  field_simp

theorem egf_zero (N : ℕ) (s : ℝ) (a : ℕ → ℝ) : egf N s 0 a = a 0 := by
  simp [egf,weight_zero]

theorem egf_at_zero (N m : ℕ) (a : ℕ → ℝ) : egf N 0 m a = a 0 := by
  rw [egf,sum_range_succ']
  simp [weight]

theorem egf_le_succ {a : ℕ → ℝ} (N : ℕ) (hs : 0 ≤ s) (ha : ∀ j, 0 ≤ a j) (m : ℕ) :
    egf N s m a ≤ egf N s (m+1) a := by
  rw [egf,egf,sum_range_succ _ (m+1)]
  exact le_add_of_nonneg_right (mul_nonneg (weight_nonneg _ hs _) (ha _))

theorem egf_add (N : ℕ) (s : ℝ) (m : ℕ) (a b : ℕ → ℝ) :
    egf N s m (fun j => a j + b j) = egf N s m a + egf N s m b := by
  simp only [egf,mul_add,sum_add_distrib]

theorem egf_scale (N : ℕ) (s : ℝ) (m : ℕ) (c : ℝ) (a : ℕ → ℝ) :
    egf N s m (fun j => c * a j) = c * egf N s m a := by
  simp_rw [egf,mul_left_comm (weight N s _) c,Finset.mul_sum]

theorem egf_shift (hN : 0 < N) (s : ℝ) (m : ℕ) (a : ℕ → ℝ) :
    egf N s (m+1) (fun j => j * (N:ℝ)⁻¹ * a (j-1)) = s * egf N s m a := by
  rw [egf,sum_range_succ',egf,Finset.mul_sum]
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.add_sub_cancel]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,weight_shift hN,mul_assoc]

theorem egf_test (N : ℕ) (s : ℝ) (m : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {F : ℕ → Ω → ℝ} (hf : ∀ j, Test (F j)) :
    Test (fun x => egf N s m (fun j => F j x)) :=
  Test.sum _ (fun j => (Test.const (weight N s j)).mul (hf j))

theorem egf_integral (N : ℕ) (s : ℝ) (m : ℕ) (μ : Measure Velocity)
    [IsProbabilityMeasure μ] {F : ℕ → Velocity → ℝ} (hf : ∀ j, Test (F j)) :
    egf N s m (fun j => ∫ z, F j z ∂μ) = ∫ z, egf N s m (fun j => F j z) ∂μ := by
  unfold egf
  rw [integral_finset_sum _ (fun j _ => ((hf j).integ μ).const_mul (weight N s j))]
  simp_rw [integral_const_mul]

theorem egf_act (D : Dimer N) (s : ℝ) (m : ℕ) (μ : Measure Velocity)
    [IsProbabilityMeasure μ] {F : ℕ → Velocity → ℝ} (hf : ∀ j, Test (F j)) (x : Velocity) :
    egf N s m (fun j => D.act μ (F j) x) = D.act μ (fun z => egf N s m (fun j => F j z)) x := by
  unfold egf
  rw [D.act_sum μ _ (fun j => (Test.const (weight N s j)).mul (hf j))]
  simp_rw [D.act_scale]

end Dimer

end Matching

end FengWangKac.Boltzmann
