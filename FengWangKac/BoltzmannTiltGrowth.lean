import FengWangKac.BoltzmannTiltDerivative

/-! # A lower bound for the physical time derivative of the matching log density -/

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
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt

def speed (n : ℕ) (L : ℝ) := L*n/((n:ℝ)-1)

theorem speed_bound (hn : 2 ≤ n) (hL : 0 ≤ L) :
    0 ≤ speed n L ∧ speed n L ≤ 2*L ∧ speed n L * n/2 ≤ L*n/2 + L := by
  have he : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hb := mul_le_mul_of_nonneg_left he hL
  unfold speed
  refine ⟨div_nonneg (by positivity) hp.le,(div_le_iff₀ hp).mpr (by linarith),?_⟩
  field_simp
  linarith

namespace Law

variable (h : Law f Q)
include h

theorem freePair_bounds (ht : 0 ≤ τ) (X : Configuration n) (i j : Fin n) :
    freePair Q τ X i j ∈ Ioc (0:ℝ) 1 := by
  have hp := one_pos.trans_le (h.bulk_lower ht Finset.univ X)
  exact ⟨div_pos (one_pos.trans_le (h.bulk_lower ht _ X)) hp,
    (div_le_one hp).mpr (partition_mono (fun _ => h.weight_nonneg _ ht _) (subset_univ _))⟩

theorem birth_nonneg (ht : 0 ≤ τ) (X : Configuration n) (i j : Fin n) :
    0 ≤ birth Q τ X i j :=
  div_nonneg (mul_nonneg (h.nonneg _) (h.freePair_bounds ht X i j).1.le) (sq_nonneg _)

theorem birth_sum_nonneg (ht : 0 ≤ τ) (X : Configuration n) : 0 ≤ pairs (birth Q τ X) :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => by
    split
    · exact h.birth_nonneg ht X i j
    exact le_rfl

theorem growth_lower (ht : 0 ≤ τ) (hu : τ ≤ 1/2) (X : Configuration n) :
    -(n:ℝ)/2 - 2*τ*n + (n:ℝ)⁻¹ * pairs (birth Q τ X) ≤ growth Q τ X := by
  have hp : 0 < 1-τ := by linarith
  have hh : (n:ℝ)/(1-τ) ≤ n + 2*τ*n := by
    rw [div_le_iff₀ hp]
    nlinarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (Nat.cast_nonneg (α := ℝ) n)]
  exact add_le_add (by linarith only [hh] : -(n:ℝ)/2 - 2*τ*n ≤ n/2 - n/(1-τ))
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (div_nonneg (by positivity) hp.le))) (h.birth_sum_nonneg ht X))

theorem physical_growth (hn : 2 ≤ n) (hL : 0 ≤ L)
    (ht : 0 ≤ τ) (hu : τ ≤ 1/2) (X : Configuration n) :
    -(L*n/2) - L*(1+4*n*τ) + L/((n:ℝ)-1) * pairs (birth Q τ X) ≤
      speed n L * growth Q τ X := by
  obtain ⟨hp,hb,he⟩ := speed_bound hn hL
  have hs : speed n L * (n:ℝ)⁻¹ = L/((n:ℝ)-1) := by
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    unfold speed
    field_simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.growth_lower ht hu X) hp)
  rw [mul_add (speed n L),← mul_assoc (speed n L) (n:ℝ)⁻¹,hs]
  linarith only [he,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ τ*(n:ℝ))]

theorem time_deriv (ht : speed n L * t ∈ Ico (0:ℝ) 1) (X : Configuration n) :
    HasDerivAt (fun s => logChange Q (speed n L * s) X)
      (speed n L * growth Q (speed n L * t) X) t := by
  rw [mul_comm (speed n L) (growth _ _ _)]
  simpa only [mul_one,Function.comp_def] using
    (h.logChange_deriv ht X).comp t ((hasDerivAt_id' t).const_mul (speed n L))

end Law

end Tilt

end Matching

end FengWangKac.Boltzmann
