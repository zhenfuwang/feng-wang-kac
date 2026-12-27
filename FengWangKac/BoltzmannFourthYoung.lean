import FengWangKac.BoltzmannFourthRoot

/-! # Young's inequality for the gain error and the fourth-root penalty -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}

private theorem square_young {q r X Y : ℝ} (hδ : 0 < δ) (hY : 0 < Y)
    (he : q^2 ≤ 64*r) :
    X*q ≤ δ*(Y*r) + 16/δ*(X^2/Y) := by
  have hp := mul_le_mul_of_nonneg_left he (sq_nonneg (δ*Y))
  field_simp
  linarith only [hp,sq_nonneg (δ*Y*q - 32*X)]

def fourthPower (z : ℝ) := 4*√√z - 2

theorem powerTest_quarter {z : ℝ} (hz : 0 ≤ z) :
    powerTest (1/4) z = fourthPower z := by
  have hh : √√z = z ^ ((1:ℝ)/4) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul hz]
    norm_num
  rw [fourthPower,powerTest,hh]
  norm_num

theorem fourth_young {x y z X Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : x = 0 → z = 0) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h0 : Y = 0 → X = 0) (hδ : 0 < δ) :
    X*(fourthPower z - (x+y)) ≤
      δ*(Y*rootIncrement x y z) + 16/δ*(X^2/Y) - X*rootPenalty x := by
  rw [le_sub_iff_add_le,← mul_add]
  have hn := rootIncrement_nonneg x y z
  rcases hY.eq_or_lt with h|h
  · rw [h0 h.symm,← h]
    simp
  rcases le_or_gt (fourthPower z - (x+y) + rootPenalty x) 0 with hp|hp
  · exact (mul_nonpos_of_nonneg_of_nonpos hX hp).trans (by positivity)
  exact square_young hδ h (fourth_root_penalty hx hy hz hp)

theorem tail_penalty {x y X : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : 0 ≤ X) :
    X * (-1 - (x+y)) ≤ -(X*rootPenalty x) := by
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith only [rootPenalty_le x hx,hy]) hX

end FengWangKac.Boltzmann
