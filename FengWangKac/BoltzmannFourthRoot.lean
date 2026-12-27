import FengWangKac.BoltzmannInformationTime

/-! # A fourth-root bound retaining one full marginal penalty -/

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

def rootPenalty (x : ℝ) := (√x - 1)^2

def rootIncrement (x y z : ℝ) := rootGap z (x*y) / √x

theorem rootPenalty_nonneg (x : ℝ) : 0 ≤ rootPenalty x := sq_nonneg _

theorem rootPenalty_le (x : ℝ) (hx : 0 ≤ x) : rootPenalty x ≤ x + 1 := by
  rw [rootPenalty,sub_sq,sq_sqrt hx]
  linarith only [sqrt_nonneg x]

theorem rootIncrement_nonneg (x y z : ℝ) : 0 ≤ rootIncrement x y z :=
  div_nonneg (gap_nonneg _ _) (sqrt_nonneg _)

private theorem fourth_square {x y z : ℝ} (hx : 0 ≤ x)
    (hp : 0 < 4*√z - 2*x - y^2 - 1) :
    x * (4*√z - 2*x - y^2 - 1)^2 ≤ 64 * (z - x*y)^2 := by
  let q := 4*√z - 2*x - y^2 - 1
  have hz : 0 ≤ z := by
    by_contra! hn
    rw [sqrt_eq_zero_of_nonpos hn.le] at hp
    linarith only [hp,sq_nonneg y,hx]
  have h₁ : 2*√x ≤ 4*√z + 2*x + y^2 + 1 := by
    nlinarith only [sq_sqrt hx,sq_nonneg (√x-1),hx,sq_nonneg y,sqrt_nonneg z]
  have h₂ : 16*(x*y) ≤ (2*x + y^2 + 1)^2 := by
    have he := mul_nonneg hx (sq_nonneg (y-1))
    nlinarith only [sq_nonneg (2*x-(y^2+1)),he]
  have h₃ : √x * q ≤ 8*(z-x*y) := by
    have hu := mul_le_mul_of_nonneg_right h₁ hp.le
    unfold q
    linarith only [hu,h₂,sq_sqrt hz]
  have h₄ := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg x) hp.le) h₃ 2
  rwa [mul_pow,sq_sqrt hx,mul_pow,show (8:ℝ)^2 = 64 by norm_num] at h₄

theorem fourth_root_penalty {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : x = 0 → z = 0)
    (hp : 0 < 4*√√z - 2 - (x+y) + rootPenalty x) :
    (4*√√z - 2 - (x+y) + rootPenalty x)^2 ≤ 64 * rootIncrement x y z := by
  have he : 4*√√z - 2 - (x+y) + rootPenalty x = 4*√√z - 2*√x - (√y)^2 - 1 := by
    rw [rootPenalty,sub_sq,sq_sqrt hx,sq_sqrt hy]
    ring
  rw [he] at hp ⊢
  have hu : 0 < x := by
    rcases hx.eq_or_lt with h|h
    · rw [hz h.symm,← h,sqrt_zero,sqrt_zero] at hp
      linarith only [hp,sq_nonneg (√y)]
    exact h
  rw [rootIncrement,rootGap,sqrt_mul hx,← mul_div_assoc,le_div_iff₀ (sqrt_pos.mpr hu),mul_comm]
  exact fourth_square (sqrt_nonneg x) hp

end FengWangKac.Boltzmann
