import FengWangKac.BoltzmannRelaxationIdentify

/-! # Convergence to the smoothed Maxwellian along the entire selected sequence -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}
variable {U₀ : Orthogonal} {κ : Velocity → ℝ} {φ₀ : ℕ → ℕ} {p₀ : Pair} {a₁ a₂ s₁ s₂ : ℝ}

theorem Samples.smoothed (hs : Samples b γ seq g B M) (hb : MildKernel b γ)
    (hγ : VerySoft γ) (hg : Third g) (he : Equilibrium g) (ha : 0 < a) :
    Tendsto (fun n => velocityL1 (blur a (seq n)) (blur a g)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  have hs' : Samples b γ (seq ∘ φ) g B M :=
    ⟨fun n => hs.slice (φ n),fun n => hs.conserved (φ n),
      fun n => hs.fisher (φ n),fun n => hs.third (φ n),
      fun n => hs.dissipation (φ n),hs.vanishing.comp hφ⟩
  obtain ⟨ψ,hψ,f,hl⟩ := hs'.limit hb hγ ha
  have ht := hs'.subseq hψ
  have hh := (hl.tight ht ha).l1
  rw [hl.unique ht hg he ha] at hh
  exact ⟨ψ,hh⟩

end Relaxation

end FengWangKac.Boltzmann
