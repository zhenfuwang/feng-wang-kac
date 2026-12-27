import FengWangKac.BoltzmannTiltComparison

/-! # Returning to the unnormalized matching reference in Lebesgue variables -/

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

def factor (n : ℕ) (τ : ℝ) := (n:ℝ)⁻¹ * τ / (1-τ)^2

def weightedPair (n : ℕ) (τ : ℝ) (Q : Pair → ℝ) (p : Pair) := factor n τ * Q p

def bulk (Q : Pair → ℝ) (τ : ℝ) (I : Finset (Fin n)) (X : Configuration n) :=
  partition I (edgeWeights (weightedPair n τ Q) X)

def density (f : Velocity → ℝ) (Q : Pair → ℝ) (τ : ℝ) (X : Configuration n) :=
  exp (n * τ / 2) * ((1-τ)^n * tensorDensity f X * bulk Q τ Finset.univ X)

theorem factor_nonneg (n : ℕ) (hτ : 0 ≤ τ) : 0 ≤ factor n τ := by unfold factor; positivity

namespace Law
variable (h : Law f Q)
include h

theorem weight_nonneg (n : ℕ) (hτ : 0 ≤ τ) (p : Pair) : 0 ≤ weightedPair n τ Q p :=
  mul_nonneg (factor_nonneg _ hτ) (h.nonneg p)

theorem bulk_lower (hτ : 0 ≤ τ) (I : Finset (Fin n)) (X : Configuration n) :
    1 ≤ bulk Q τ I X := one_le _ (fun _ => h.weight_nonneg _ hτ _)

theorem density_pos (hτ : τ ∈ Ico (0:ℝ) 1) (X : Configuration n) :
    0 < Tilt.density f Q τ X :=
  mul_pos (exp_pos _) (mul_pos (mul_pos (pow_pos (sub_pos.mpr hτ.2) _)
    (tensorDensity_pos h.density.pos _)) (one_pos.trans_le (h.bulk_lower hτ.1 _ _)))

theorem dimer_ratio (hτ : τ ∈ Ico (0:ℝ) 1) (n : ℕ) :
    (h.dimer hτ n).ratio = weightedPair n τ Q := by
  funext p
  have hx := h.relative_pos hτ p.1
  have hy := h.relative_pos hτ p.2
  have ht := sub_pos.mpr hτ.2
  change ((n:ℝ)⁻¹ * joint f Q τ p) / (solo f Q τ p.1 * solo f Q τ p.2) = _
  unfold joint solo weightedPair factor
  field_simp

theorem dimer_singles (hτ : τ ∈ Ico (0:ℝ) 1) (X : Configuration n) :
    (h.dimer hτ n).singles Finset.univ X * tensorDensity (mixture f Q τ) X =
      (1-τ)^n * tensorDensity f X := by
  rw [Dimer.singles,tensorDensity,tensorDensity,← Finset.prod_mul_distrib]
  have he (i : Fin n) :
      (h.dimer hτ n).single (X i) * mixture f Q τ (X i) = (1-τ) * f (X i) := by
    change solo f Q τ (X i) * _ = _
    rw [solo,mixture,← mul_assoc,div_mul_cancel₀ _ (h.relative_pos hτ _).ne']
  simp_rw [he]
  rw [Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem reference_eq (hτ : τ ∈ Ico (0:ℝ) 1) (X : Configuration n) :
    (h.dimer hτ n).reference τ X * tensorDensity (mixture f Q τ) X = Tilt.density f Q τ X := by
  rw [Dimer.reference,Dimer.Z,h.dimer_ratio hτ,Tilt.density,bulk,← h.dimer_singles hτ X]
  ring

end Law

end Tilt

end Matching

end FengWangKac.Boltzmann
