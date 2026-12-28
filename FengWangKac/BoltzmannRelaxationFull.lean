import FengWangKac.BoltzmannRelaxationDeficit

/-! # Energy-weighted convergence on the full time axis and in time average -/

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

theorem weighted_limit (hu : Regular b γ u) (hg : Stationary g d M l D)
    (hs : Conserved u g) (hr : Relaxes u g) :
    Tendsto (fun t => weightedDistance (u t) g) atTop (𝓝 0) := by
  have he := (hr.2.const_mul (2 * moment 4 g)).sqrt
  rw [mul_zero,Real.sqrt_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _))
    ?_ he
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice ht
  exact weighted_estimate hf hg (hs t ht)

theorem weighted (hu : Regular b γ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : FisherBound u B) :
    let g := equilibriumDensity (u 0)
    Tendsto (fun t => weightedDistance (u t) g) atTop (𝓝 0) ∧ WeightedAverage u g := by
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice le_rfl
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary (heat_pos hf) (bulk (u 0))
  have hl := weighted_limit hu hg (LongTime.conserved hu hb.folded hγ)
    (relaxation hu hb hγ hB)
  exact ⟨hl,average_limit (fun _ ht => continuous_weighted hu hg ht)
    (fun _ => integral_nonneg (fun _ => abs_nonneg _)) hl⟩

end Relaxation

end FengWangKac.Boltzmann
