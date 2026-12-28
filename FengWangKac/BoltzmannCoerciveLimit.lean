import FengWangKac.BoltzmannCoerciveInvariant

/-! # Classification of the limiting normalized logarithms -/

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

structure Converges (c C a A : ℝ) (g : Velocity → ℝ)
    (seq : ℕ → Velocity → ℝ) (scale : ℕ → ℝ) (h : Velocity → ℝ) : Prop
    extends Vanishing c C a A g seq scale where
  continuous : Continuous h
  limit : ∀ v, Tendsto (fun n => reconstruct (logs g seq scale n) v) atTop (𝓝 (h v))

theorem Vanishing.extract (d : Vanishing c C a A g seq scale) :
    ∃ seq' scale' h, Converges c C a A g seq' scale' h := by
  obtain ⟨seq',scale',d',h,hc,he⟩ := d.compact
  exact ⟨seq',scale',h,d',hc,he⟩

theorem Converges.classify (d : Converges c C a A g seq scale h) :
    ∃ x z y, h = Relaxation.polynomial x z y :=
  (invariant d.continuous (d.toVanishing.zero d.limit)).classify d.continuous

end HardRelaxation

end FengWangKac.Boltzmann
