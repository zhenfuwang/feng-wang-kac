import FengWangKac.BoltzmannCoerciveAscoli
import FengWangKac.ItoSummable

/-! # Sequences with summable normalized hard sphere production -/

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

def logs (g : Velocity → ℝ) (seq : ℕ → Velocity → ℝ) (scale : ℕ → ℝ) :=
  fun n => signal (scale n) (seq n) g

structure Vanishing (c C a A : ℝ) (g : Velocity → ℝ)
    (seq : ℕ → Velocity → ℝ) (scale : ℕ → ℝ) : Prop where
  trial : ∀ n, Trial c C a A g (seq n) (scale n)
  finite : Summable (fun n => scale n ^ 2 * production (seq n))

namespace Vanishing
variable (d : Vanishing c C a A g seq scale)
include d

theorem subsequence (hφ : StrictMono φ) :
    Vanishing c C a A g (seq ∘ φ) (scale ∘ φ) :=
  ⟨fun n => d.trial (φ n),d.finite.comp_injective hφ.injective⟩

theorem on_balls : OnBalls (fun n => reconstruct (logs g seq scale n)) := by
  intro R hR
  obtain ⟨K,hK,hk⟩ := reconstruct_regular (d.trial 0).base.lower_pos A R hR
  exact ⟨K,hK,fun n => hk (d.trial n)⟩

theorem compact :
    ∃ (seq' : ℕ → Velocity → ℝ) (scale' : ℕ → ℝ), Vanishing c C a A g seq' scale' ∧
      ∃ h : Velocity → ℝ, Continuous h ∧ ∀ v,
        Tendsto (fun n => reconstruct (logs g seq' scale' n) v) atTop (𝓝 (h v)) := by
  obtain ⟨φ,hφ,h,hc,he⟩ := d.on_balls.subsequence
  exact ⟨_,_,d.subsequence hφ,h,hc,he⟩

end Vanishing

end HardRelaxation

end FengWangKac.Boltzmann
