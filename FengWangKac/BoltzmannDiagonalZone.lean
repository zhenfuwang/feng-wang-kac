import FengWangKac.BoltzmannDeflectionCut

/-! # Absorbing energy weights with the strict softness margin above minus three -/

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

namespace DiagonalZone

theorem size_le (hz : DiagonalZone γ p) (hγ : VerySoft γ) :
    √(pairSize p) * speed p ≤ 1 := by
  have hr := speed_nonneg p
  rcases hr.eq_or_lt with he | he
  · simp [← he]
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,Real.sq_sqrt (pairSize_pos _).le,one_pow,← Real.rpow_two]
  exact (mul_le_mul (le_self_pow₀ (pairSize_one p) (by decide : 2 ≠ 0))
    (Real.rpow_le_rpow_of_exponent_ge he hz.1 (by linarith [hγ.2] : γ+3 ≤ 2))
    (Real.rpow_nonneg hr _) (sq_nonneg _)).trans hz.2

theorem growth (hz : DiagonalZone γ p) (hγ : VerySoft γ) (hL : 0 ≤ L) (σ : Direction) :
    2*L*√(pairSize p)*‖shift p σ‖ ≤ 2*L := by
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity)
    ((mul_le_mul_of_nonneg_left (shift_le_speed p σ) (Real.sqrt_nonneg _)).trans (hz.size_le hγ))

theorem radial (hz : DiagonalZone γ p) :
    pairSize p^2 * radialFactor γ (speed p) ≤ radialFactor (-3) (speed p) := by
  rcases (speed_nonneg p).eq_or_lt with he | he
  · simp [radialFactor,← he]
  have hr : radialFactor γ (speed p) = speed p^(γ+3) * radialFactor (-3) (speed p) := by
    rw [radialFactor,radialFactor,← mul_assoc,← Real.rpow_add he]
    congr 2
    ring
  rw [hr,← mul_assoc]
  exact mul_le_of_le_one_left (radialFactor_nonneg _ he.le) hz.2

theorem angular (hz : DiagonalZone γ p) (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z) :
    pairSize p^2 * angularEnergy W p ≤ radialFactor (-3) (speed p) * b.betaTwo := by
  refine (mul_le_mul_of_nonneg_left (angularEnergy_le hb hw p) (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hz.radial b.second_pos.le

end DiagonalZone

def InDiagonal (W : Rate) (γ : ℝ) : Prop :=
  ∀ z : Event, W z ≠ 0 → DiagonalZone γ z.1

theorem InDiagonal.mono (hz : InDiagonal W γ) (hw : ∀ z, W' z ≤ W z) :
    InDiagonal W' γ := fun z h => hz z (((W'.nonneg z).lt_of_ne h.symm).trans_le (hw z)).ne'

theorem diagonalCut_support (γ : ℝ) (W : Rate) : InDiagonal ((diagonalCut γ).keep W) γ :=
  fun _ hz => (diagonalCut γ).support hz

end FengWangKac.Boltzmann
