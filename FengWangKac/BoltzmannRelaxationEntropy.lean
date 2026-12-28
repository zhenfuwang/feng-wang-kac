import FengWangKac.BoltzmannRelaxationDerivative

/-! # A uniform lower bound for entropy and the penalized functional -/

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

theorem entropy_lower (hu : Regular b γ u) (hb : PowerAngles b β ν₀ θ l D)
    (hγ : VerySoft γ) (ht : 0 ≤ t) :
    boltzmannEntropy (equilibriumDensity (u 0)) ≤ boltzmannEntropy (u t) := by
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice ht
  obtain ⟨_,_,_,_,_,hi⟩ := hu.slice le_rfl
  have hτ := heat_pos hi
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hτ (bulk (u 0))
  have he := log_balance hτ hf.density hf.bounds (LongTime.conserved hu hb.folded hγ t ht)
  have hk := entropy_nonneg hu hb hγ hg ht
  rw [LongTime.entropy_difference hf.density hg.density hf.bounds hg.bounds he,
    integral_sub (entropy_integrable hf)] at hk
  · exact sub_nonneg.mp hk
  simpa only [pow_one] using log_int hg.density hg.bounds hg.density hg.bounds (by decide : 0 < 1)

def functional (ε : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  boltzmannEntropy (u t) + ε * moment 6 (u t)

def derivative (b : Angular) (γ ε : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  -dissipationRate b γ (u t) + ε * ∫ v, sixth v * softQ b γ (u t) v

theorem lower (hu : Regular b γ u) (hb : PowerAngles b β ν₀ θ l D)
    (hγ : VerySoft γ) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    boltzmannEntropy (equilibriumDensity (u 0)) ≤ functional ε u t :=
  (entropy_lower hu hb hγ ht).trans
    (le_add_of_nonneg_right (mul_nonneg hε (moment_nonneg (hu.density ht) _)))

theorem differentiable (hu : Regular b γ u) (hb : b.Folded) (hγ : VerySoft γ)
    (ε : ℝ) (ht : 0 < t) :
    HasDerivAt (functional ε u) (derivative b γ ε u t) t := by
  obtain ⟨_,_,_,_,_,hq⟩ := hu (t+1) (by positivity)
  have ht' : t ∈ Ioo 0 (t+1) := ⟨ht,lt_add_one _⟩
  exact (entropy_derivative hq hb hγ ht').add ((sixth_derivative hq hb hγ ht').const_mul ε)

end Relaxation

end FengWangKac.Boltzmann
