import FengWangKac.BoltzmannMatchingDerivative
import FengWangKac.BoltzmannTiltOccupation

/-! # Differentiating the matching likelihood along the clock parameter -/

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

def slope (n : ℕ) (τ : ℝ) := (1 + 2*τ/(1-τ)) * (n:ℝ)⁻¹

def freePair (Q : Pair → ℝ) (τ : ℝ) (X : Configuration n) (i j : Fin n) :=
  bulk Q τ (Finset.univ \ ends (i,j)) X / bulk Q τ Finset.univ X

def birth (Q : Pair → ℝ) (τ : ℝ) (X : Configuration n) (i j : Fin n) :=
  Q (X i,X j) * freePair Q τ X i j / (1-τ)^2

def logChange (Q : Pair → ℝ) (τ : ℝ) (X : Configuration n) :=
  n * τ / 2 + n * log (1-τ) + log (bulk Q τ Finset.univ X)

def growth (Q : Pair → ℝ) (τ : ℝ) (X : Configuration n) :=
  n / 2 - n / (1-τ) + slope n τ * pairs (birth Q τ X)

theorem factor_deriv (hτ : τ < 1) (n : ℕ) :
    HasDerivAt (factor n) (slope n τ / (1-τ)^2) τ := by
  have h := sub_pos.mpr hτ
  unfold factor slope
  convert ((hasDerivAt_id' τ).const_mul (n:ℝ)⁻¹).div
    (((hasDerivAt_id' τ).const_sub 1).pow 2) (pow_ne_zero _ h.ne') using 1
  norm_num
  field_simp

theorem bulk_deriv (hτ : τ < 1) (Q : Pair → ℝ) (X : Configuration n) :
    HasDerivAt (fun t => bulk Q t Finset.univ X)
      (∑ e ∈ edges n, bulk Q τ (Finset.univ \ ends e) X *
        (slope n τ / (1-τ)^2 * Q (X e.1,X e.2))) τ := by
  apply partition_deriv (W := fun t => edgeWeights (weightedPair n t Q) X)
  exact fun e => (factor_deriv hτ n).mul_const _

namespace Law
variable (h : Law f Q)
include h

theorem log_bulk_deriv (hτ : τ ∈ Ico (0:ℝ) 1) (X : Configuration n) :
    HasDerivAt (fun t => log (bulk Q t Finset.univ X))
      (slope n τ * pairs (birth Q τ X)) τ := by
  have hu := one_pos.trans_le (h.bulk_lower hτ.1 Finset.univ X)
  convert (bulk_deriv hτ.2 Q X).log hu.ne' using 1
  have he := edge_sum (n := n) (fun e => birth Q τ X e.1 e.2)
  dsimp only at he
  rw [← he,Finset.mul_sum,Finset.sum_div]
  exact sum_congr rfl fun e _ => by unfold birth freePair; ring

theorem logChange_deriv (hτ : τ ∈ Ico (0:ℝ) 1) (X : Configuration n) :
    HasDerivAt (fun t => logChange Q t X) (growth Q τ X) τ := by
  have hp := sub_pos.mpr hτ.2
  unfold logChange growth
  apply HasDerivAt.add _ (h.log_bulk_deriv hτ X)
  convert (((hasDerivAt_id' τ).const_mul (n:ℝ)).div_const 2).add
    ((((hasDerivAt_id' τ).const_sub 1).log hp.ne').const_mul (n:ℝ)) using 1
  ring

theorem log_density (hτ : τ ∈ Ico (0:ℝ) 1) (X : Configuration n) :
    log (Tilt.density f Q τ X) = log (tensorDensity f X) + logChange Q τ X := by
  have hp := sub_pos.mpr hτ.2
  have hv := tensorDensity_pos h.density.pos X
  have hb := one_pos.trans_le (h.bulk_lower hτ.1 Finset.univ X)
  rw [Tilt.density,log_mul (exp_pos _).ne' (by positivity),log_exp,
    log_mul (by positivity) hb.ne',log_mul (by positivity) hv.ne',log_pow,logChange]
  ring

end Law

end Tilt

end Matching

end FengWangKac.Boltzmann
