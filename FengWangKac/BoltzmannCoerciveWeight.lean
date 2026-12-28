import FengWangKac.BoltzmannCoerciveAxis

/-! # A signed angular weight with uniform positive mean -/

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

def sectorWeight (p : Pair) (σ : Direction) := 1 - 2 * dot (axis p) σ ^ 2

theorem sector_le (p : Pair) (σ : Direction) : sectorWeight p σ ≤ 1 :=
  sub_le_self _ (by positivity)

theorem sector_positive (h : 0 < sectorWeight p σ) :
    energy p/8 ≤ ‖(outgoing p σ).1‖^2 ∧ energy p/8 ≤ ‖(outgoing p σ).2‖^2 := by
  apply balanced
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  unfold sectorWeight at h
  linarith only [h]

theorem sector_integrable (p : Pair) : Integrable (sectorWeight p) surface :=
  (integrable_const _).sub ((dot_square_int (axis p)).const_mul 2)

theorem sector_mean (p : Pair) :
    (∫ σ, sectorWeight p σ ∂surface) = 4*π/3 := by
  unfold sectorWeight
  rw [integral_sub (integrable_const _) ((dot_square_int (axis p)).const_mul 2),
    integral_const,integral_const_mul,dot_square_integral,surface_mass,smul_eq_mul]
  ring

end HardRelaxation

end FengWangKac.Boltzmann
