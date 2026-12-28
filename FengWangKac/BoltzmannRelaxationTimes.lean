import FengWangKac.BoltzmannRelaxationSlope

/-! # A sequence of late times with vanishing entropy dissipation and tight energy -/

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

structure Times (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (times : ℕ → ℝ)
    (M : ℝ) : Prop where
  positive : ∀ n, 1 ≤ times n
  late : Tendsto times atTop atTop
  third : ∀ n, moment 3 (u (times n)) ≤ M
  vanishing : Tendsto (fun n => dissipationRate b γ (u (times n))) atTop (𝓝 0)

theorem times_exist (hu : Regular b γ u) (hb : PowerAngles b β ν₀ θ l D)
    (hγ : VerySoft γ) (hB : CubicBound u B) :
    ∃ times M, Times b γ u times M := by
  obtain ⟨K,hK⟩ := uniform_production hu hb.folded hγ hB
  choose times ht hm he using fun n : ℕ => selection hu hb hγ (stepSize_range zero_lt_one n).1
    (show 1 ≤ (n:ℝ)+1 from le_add_of_nonneg_left (Nat.cast_nonneg _)) hK
  have hh (n : ℕ) : 1 ≤ times n :=
    (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans (ht n).le
  refine ⟨times,K+1,hh,tendsto_atTop_mono (fun n =>
    (le_add_of_nonneg_right zero_le_one).trans (ht n).le) tendsto_natCast_atTop_atTop,hm,?_⟩
  have hl := ((stepSize_limit 1).mul_const (3/4 * b.betaTwo)).mul_const (K+1)
  rw [zero_mul,zero_mul] at hl
  exact squeeze_zero (fun n => rate_nonneg (hu.density (zero_le_one.trans (hh n))) b γ) he hl

end Relaxation

end FengWangKac.Boltzmann
