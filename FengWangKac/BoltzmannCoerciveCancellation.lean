import FengWangKac.BoltzmannCoerciveRectangle

/-! # Comparing both diagonals with one common outgoing pair -/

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

def pairSum (h : Velocity → ℝ) (p : Pair) := h p.1 + h p.2

def violation (h : Velocity → ℝ) (e : Event) :=
  pairSum h (before e) - pairSum h (after e)

def diagonalGap (S P Q : Offset) (h : Velocity → ℝ) (p : Pair) :=
  pairSum h (positions S (S+P+Q) p) - pairSum h (positions (S+P) (S+Q) p)

theorem Rectangle.cancel {P Q : Offset} (hr : Rectangle P Q) (S : Offset)
    (h : Velocity → ℝ) (p : Pair) (σ : Direction) :
    diagonalGap S P Q h p = violation h (positions S (S+P+Q) p,σ) -
      violation h (positions (S+P) (S+Q) p,σ) := by
  simp only [diagonalGap,violation,before,after,hr.same_sphere]
  ring

theorem Rectangle.control {P Q : Offset} (hr : Rectangle P Q) (S : Offset)
    (h : Velocity → ℝ) (p : Pair) (σ : Direction) :
    diagonalGap S P Q h p ^ 2 ≤ 2 *
      (violation h (positions S (S+P+Q) p,σ) ^ 2 +
        violation h (positions (S+P) (S+Q) p,σ) ^ 2) := by
  rw [hr.cancel S h p σ]
  nlinarith only [sq_nonneg (violation h (positions S (S+P+Q) p,σ) +
    violation h (positions (S+P) (S+Q) p,σ))]

end HardRelaxation

end FengWangKac.Boltzmann
