import FengWangKac.BoltzmannPovznerGeometry
import FengWangKac.BoltzmannHardSphereKernel
import FengWangKac.BoltzmannHardContrast

/-! # An angular sector where both outgoing particles retain a fixed energy fraction -/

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

def axis (p : Pair) : Direction := incoming (p.1+p.2,0)

theorem axis_eq (p : Pair) :
    ‖p.1+p.2‖ • (axis p : Velocity) = p.1 + p.2 := by
  simpa [speed,relative,axis] using relative_eq (p.1+p.2,0)

theorem product_speed (p : Pair) : ‖p.1+p.2‖ * speed p ≤ energy p := by
  have h := sq_nonneg (‖p.1+p.2‖ - speed p)
  rw [sub_sq,speed,relative,norm_add_sq_real,norm_sub_sq_real] at h
  unfold speed relative energy
  linarith only [h]

theorem axis_imbalance (p : Pair) (σ : Direction) :
    imbalance (outgoing p σ) = ‖p.1+p.2‖ * speed p * dot (axis p) σ := by
  rw [imbalance_inner,momentum,relative_outgoing]
  conv_lhs => lhs; rw [← axis_eq p]
  rw [real_inner_smul_right,real_inner_smul_left,dot]
  ring

theorem balanced (p : Pair) {σ : Direction} (hσ : |dot (axis p) σ| ≤ 3/4) :
    energy p/8 ≤ ‖(outgoing p σ).1‖^2 ∧ energy p/8 ≤ ‖(outgoing p σ).2‖^2 := by
  have hi : |imbalance (outgoing p σ)| ≤ energy p * (3/4) := by
    rw [axis_imbalance,abs_mul,abs_of_nonneg (mul_nonneg (norm_nonneg _) (speed_nonneg _))]
    exact mul_le_mul (product_speed p) hσ (abs_nonneg _) (energy_nonneg p)
  have he : ‖(outgoing p σ).1‖^2 + ‖(outgoing p σ).2‖^2 = energy p := energy_outgoing _ _
  unfold imbalance at hi
  constructor <;> linarith only [he,(abs_le.mp hi).1,(abs_le.mp hi).2]

end HardRelaxation

end FengWangKac.Boltzmann
