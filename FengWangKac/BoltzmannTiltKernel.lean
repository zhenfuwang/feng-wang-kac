import FengWangKac.BoltzmannMatchingTilt

/-! # Singleton and pair weights relative to the mixture law -/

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

def solo (f : Velocity → ℝ) (Q : Pair → ℝ) (τ : ℝ) (x : Velocity) :=
  (1-τ) / relative f Q τ x

def joint (f : Velocity → ℝ) (Q : Pair → ℝ) (τ : ℝ) (p : Pair) :=
  τ * Q p / (relative f Q τ p.1 * relative f Q τ p.2)

namespace Law

variable (h : Law f Q) (hτ : τ ∈ Ico (0:ℝ) 1)
include h hτ

theorem joint_le (p : Pair) :
    joint f Q τ p ≤ τ * Q p / (1-τ)^2 := by
  have hp := sub_pos.mpr hτ.2
  rw [joint,sq]
  exact div_le_div_of_nonneg_left (mul_nonneg hτ.1 (h.nonneg _)) (mul_pos hp hp)
    (mul_le_mul (h.relative_lower hτ.1 _) (h.relative_lower hτ.1 _) hp.le
      (h.relative_pos hτ _).le)

theorem joint_bounded : ∃ K : ℝ, ∀ p, joint f Q τ p ≤ K := by
  obtain ⟨C,hC⟩ := h.test.bound
  exact ⟨τ * C / (1-τ)^2,fun p => (h.joint_le hτ p).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hC p)) hτ.1) (sq_nonneg _))⟩

def dimer (h : Law f Q) (hτ : τ ∈ Ico (0:ℝ) 1) (N : ℕ) : Dimer N where
  single := solo f Q τ
  kernel := joint f Q τ
  singleMeas := measurable_const.div (h.relative_test τ).meas
  kernelMeas := (measurable_const.mul h.test.meas).div
    (((h.relative_test τ).meas.comp measurable_fst).mul
      ((h.relative_test τ).meas.comp measurable_snd))
  positive x := div_pos (sub_pos.mpr hτ.2) (h.relative_pos hτ x)
  atMostOne x := (div_le_one (h.relative_pos hτ x)).mpr (h.relative_lower hτ.1 _)
  nonneg p := div_nonneg (mul_nonneg hτ.1 (h.nonneg _))
    (mul_pos (h.relative_pos hτ _) (h.relative_pos hτ _)).le
  symmetry p := by rw [joint,joint,h.symm,mul_comm (relative f Q τ p.1)]; rfl
  bounded := h.joint_bounded hτ

theorem single_mass :
    (∫ x, solo f Q τ x ∂velocityLaw (mixture f Q τ)) = 1-τ := by
  letI := velocityLaw_prob h.density
  rw [h.integrate hτ]
  simp_rw [solo,div_mul_cancel₀ _ (h.relative_pos hτ _).ne']
  simp

theorem row_identity (x : Velocity) :
    solo f Q τ x + (∫ y, joint f Q τ (x,y) ∂velocityLaw (mixture f Q τ)) = 1 := by
  rw [h.integrate hτ]
  have he (y : Velocity) : joint f Q τ (x,y) * relative f Q τ y =
      τ / relative f Q τ x * Q (x,y) := by
    have hx := h.relative_pos hτ x
    have hy := h.relative_pos hτ y
    simp only [joint]
    field_simp
  simp_rw [he,integral_const_mul]
  change (1-τ) / relative f Q τ x + τ / relative f Q τ x * partner f Q x = 1
  rw [div_mul_eq_mul_div,← add_div]
  exact div_self (h.relative_pos hτ x).ne'

theorem row_bound (N : ℕ) :
    (h.dimer hτ N).RowBound (velocityLaw (mixture f Q τ)) := by
  intro x
  change solo f Q τ x + (h.dimer hτ N).row _ x ≤ 1
  rw [Dimer.row_eq]
  exact (h.row_identity hτ x).le

end Law

end Tilt

end Matching

end FengWangKac.Boltzmann
