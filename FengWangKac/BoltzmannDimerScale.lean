import FengWangKac.BoltzmannDimerFirstTrace

/-! # Sixth-power cost at the physical velocity radius -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal

namespace Dimer
variable {D : Dimer N}
variable {ι : Type*} [Fintype ι] {J₀ : Set Velocity} {δ₀ : ℝ}

def momentCost (M : ℝ) := 9 + traceCost 2 M

theorem momentCost_pos (h : 0 ≤ M₀) : 0 < momentCost M₀ := by
  unfold momentCost traceCost firstCost gridCost
  positivity

theorem trace_scale (hR : 1 ≤ R) :
    traceCost (2 * R) (M₀ * R) ≤ traceCost 2 M₀ * R^6 := by
  have hg : gridCost (2 * R) (M₀ * R) = gridCost 2 M₀ * R^6 := by unfold gridCost; ring
  have hu : 1 ≤ R^6 := one_le_pow₀ hR
  have h₁ : firstCost (2 * R) (M₀ * R) ≤ firstCost 2 M₀ * R^6 := by
    unfold firstCost
    rw [hg]
    linarith only [hu,mul_le_mul_of_nonneg_left hu (exp_pos (1/2)).le]
  unfold traceCost
  rw [hg]
  linarith only [mul_le_mul_of_nonneg_left h₁ (exp_pos 1).le]

theorem Geometry.sixth_power [IsProbabilityMeasure μ]
    (hg : D.Geometry (2*R) (M₀*R)) (h : D.RowBound μ)
    (hN : 0 < N) (hR : 1 ≤ R) (hl : level N ≤ R^2)
    (ht : (∫ x, D.single x ∂μ) ≤ 1 - τ) :
    (∫ X, (D.reference τ X)^2 ∂law μ N) ≤ exp (momentCost M₀ * R^6) := by
  refine (hg.moment_bound h hN ht).trans (exp_le_exp.mpr ?_)
  have hl' := hl.trans (pow_le_pow_right₀ hR (by decide : 2 ≤ 6))
  rw [momentCost,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hl' (by norm_num)) (trace_scale hR)

theorem Geometry.log_second [IsProbabilityMeasure μ]
    (hg : D.Geometry (2*R) (M₀*R)) (h : D.RowBound μ)
    (hN : 0 < N) (hR : 1 ≤ R) (hl : level N ≤ R^2)
    (ht : (∫ x, D.single x ∂μ) ≤ 1 - τ) :
    log (∫ X, (D.reference τ X)^2 ∂law μ N) ≤ momentCost M₀ * R^6 := by
  have hp : 0 < ∫ X, (D.reference τ X)^2 ∂law μ N := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
      (((D.reference_test τ).pow 2).integ _)).mpr
    simp [Function.support,(D.reference_pos τ _).ne']
  exact (log_le_iff_le_exp hp).mpr (hg.sixth_power h hN hR hl ht)

end Dimer

end Matching

end FengWangKac.Boltzmann
