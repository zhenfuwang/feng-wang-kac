import FengWangKac.BoltzmannCoerciveCancellation

/-! # Eliminating the singular intermediate offset by a second collision -/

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

theorem rectangle_one : Rectangle (LinearMap.id : Offset) twist :=
  ⟨id_change,twist_perp⟩

theorem rectangle_two : Rectangle shear transverse := ⟨shear_change,shear_perp⟩

def translate (T : Offset) (h : Velocity → ℝ) (p : Pair) := h (p.1 + T p.2)

/-- All five translates have invertible displacement maps. -/
def five (h : Velocity → ℝ) (p : Pair) :=
  translate LinearMap.id h p - translate (LinearMap.id+twist) h p +
    translate (twist+shear) h p + translate (twist+transverse) h p -
    translate (twist+shear+transverse) h p

theorem elimination (h : Velocity → ℝ) (p : Pair) :
    h p.1 - five h p =
      diagonalGap 0 LinearMap.id twist h p + diagonalGap twist shear transverse h p := by
  simp only [diagonalGap,pairSum,positions,zero_add,LinearMap.zero_apply,add_zero,five,translate]
  ring

theorem five_control (h : Velocity → ℝ) (p : Pair) :
    (h p.1 - five h p)^2 ≤ 2 * (diagonalGap 0 LinearMap.id twist h p ^ 2 +
      diagonalGap twist shear transverse h p ^ 2) := by
  rw [elimination]
  nlinarith only [sq_nonneg (diagonalGap 0 LinearMap.id twist h p -
    diagonalGap twist shear transverse h p)]

end HardRelaxation

end FengWangKac.Boltzmann
