import FengWangKac.BoltzmannCoerciveIntegrable

/-! # Dual quadratic estimates for symmetric entropy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}

theorem min_distance (hx : 0 < x) (hy : 0 < y) :
    min x y * distance x y ≤ |x-y| := by
  have h₀ : ∀ a b : ℝ, 0 < b → b ≤ a → b * (log a - log b) ≤ a-b := by
    intro a b hb h
    have ha := hb.trans_le h
    have he := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at he
    exact (mul_le_mul_of_nonneg_left he hb.le).trans_eq
      (by rw [mul_sub,mul_div_cancel₀ _ hb.ne',mul_one])
  rcases le_total y x with h|h
  · rw [min_eq_right h,distance,abs_of_nonneg (sub_nonneg.mpr (log_le_log hy h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact h₀ x y hy h
  rw [min_eq_left h,distance_comm,distance,abs_of_nonneg (sub_nonneg.mpr (log_le_log hx h)),
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact h₀ y x hx h

theorem max_distance (hx : 0 < x) (hy : 0 < y) :
    |x-y| ≤ max x y * distance x y := by
  have h : |x-y| = max x y - min x y := by
    rcases le_total y x with h|h
    · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    rw [max_eq_right h,min_eq_left h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  rw [h,max_decay hx hy]
  have hb := (decay_upper (distance x y)).trans (min_le_left _ _)
  simpa only [mul_sub,mul_one] using mul_le_mul_of_nonneg_left hb (le_max_of_le_left hx.le :
    0 ≤ max x y)

theorem log_square (hx : 0 < x) (hy : 0 < y) :
    min x y * (log x - log y)^2 ≤ contrast x y := by
  rw [contrast_abs hx hy,← sq_abs,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (min_distance hx hy) (distance_nonneg _ _)

theorem diff_square (hx : 0 < x) (hy : 0 < y) :
    (x-y)^2 ≤ max x y * contrast x y := by
  rw [contrast_abs hx hy,← sq_abs,sq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (max_distance hx hy) (abs_nonneg _)

end HardRelaxation

end FengWangKac.Boltzmann
