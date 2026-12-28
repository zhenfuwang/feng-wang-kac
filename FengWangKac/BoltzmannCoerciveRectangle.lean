import FengWangKac.BoltzmannCoercivePairs

/-! # The two diagonals of each rectangle give the same collision sphere -/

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

variable {P Q S : Offset}

theorem Rectangle.center_eq (P Q S : Offset) (p : Pair) :
    center (positions S (S+P+Q) p) = center (positions (S+P) (S+Q) p) := by
  simp only [positions,center,LinearMap.add_apply]
  congr 1
  abel

theorem Rectangle.speed_eq (h : Rectangle P Q) (S : Offset) (p : Pair) :
    speed (positions S (S+P+Q) p) = speed (positions (S+P) (S+Q) p) := by
  have hi : relative (positions S (S+P+Q) p) = -(P p.2 + Q p.2) := by
    simp only [positions,relative,LinearMap.add_apply]
    abel
  have ho : relative (positions (S+P) (S+Q) p) = P p.2 - Q p.2 := by
    simp only [positions,relative,LinearMap.add_apply]
    abel
  unfold speed
  rw [hi,ho,norm_neg]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_add_sq_real,norm_sub_sq_real,h.perpendicular]
  ring

theorem Rectangle.same_sphere (h : Rectangle P Q) (S : Offset) (p : Pair) (σ : Direction) :
    outgoing (positions S (S+P+Q) p) σ = outgoing (positions (S+P) (S+Q) p) σ := by
  rw [outgoing,outgoing,Rectangle.center_eq P Q S,h.speed_eq]

end HardRelaxation

end FengWangKac.Boltzmann
