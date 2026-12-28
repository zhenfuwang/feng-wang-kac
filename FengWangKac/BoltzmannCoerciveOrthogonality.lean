import FengWangKac.BoltzmannCoerciveMoments

/-! # Orthogonality and tail integrability of the limiting normalized log -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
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
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

namespace Converges
variable (d : Converges c C a A g seq scale h)
include d

theorem test : ∃ K, QuadraticTest h K := by
  obtain ⟨x,z,y,rfl⟩ := d.classify
  exact ⟨_,Relaxation.polynomial_test x z y⟩

theorem gaussian_square : Integrable (fun v => bell C a v * (h v)^2) := by
  obtain ⟨_,hk⟩ := d.test
  exact test_square (d.trial 0).base.upper_pos (d.trial 0).base.decay hk

theorem orthogonal (n : ℕ) :
    Integrable (fun v => current (scale n) (seq n) g v * h v) ∧
      (∫ v, current (scale n) (seq n) g v * h v) = 0 := by
  obtain ⟨x,z,y,rfl⟩ := d.classify
  exact (d.trial n).orthogonal x z y

end Converges

end HardRelaxation

end FengWangKac.Boltzmann
