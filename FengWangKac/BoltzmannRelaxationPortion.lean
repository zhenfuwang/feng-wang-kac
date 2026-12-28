import FengWangKac.BoltzmannRelaxationReflection

/-! # Truncating the signed majorant on precisely the retained collisions -/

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

theorem cover (hb : b.Folded) (γ : ℝ) : AECover events (𝓝[>] (0:ℝ)) (portion b γ) :=
  ⟨ae_of_all _ fun x => (eventually_good_cut hb).and (eventually_full hb γ x),
    (portion_cover hb γ).measurableSet⟩

theorem raw_bound (ht : Threshold γ A R) (ha : 0 ≤ A) (hγ : VerySoft γ)
    (hf : PositiveDensity f) (he : GoodCut b ε) (p : Pair) (σ : Direction) :
    raw (cutoff b γ ε) f (p,σ) + raw (cutoff b γ ε) f (p,mirror (incoming p) σ) ≤
      (portion b γ ε).indicator (majorant b γ A R f) (p,σ) := by
  rw [raw_sum (he.part hγ).axial]
  have hr := portion_rate he γ (fun x => mirrorSum (pairSum sixth) x.1 x.2) (p,σ)
  dsimp only at hr
  rw [← hr]
  by_cases hx : (p,σ) ∈ portion b γ ε
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_left (full_bound ht ha hγ b p σ) (product_pos hf _).le
  rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero,mul_zero]

theorem cut_bound (ht : Threshold γ A R) (ha : 0 ≤ A) (hγ : VerySoft γ)
    (hf : LogSlice f c C a A' L) (he : GoodCut b ε)
    (hi : Integrable (majorant b γ A R f) events) :
    4 * (∫ v, sixth v * Q (cutoff b γ ε) f f v) ≤
      ∫ x in portion b γ ε, majorant b γ A R f x ∂events := by
  obtain ⟨hj,hq⟩ := raw_integral hf he hγ
  have hm := (cover he.folded γ).measurableSet ε
  rw [← integral_indicator hm,hq,← mul_assoc,show (4:ℝ)*(1/2) = 2 by norm_num]
  exact reflection hj (hi.indicator hm) (raw_bound ht ha hγ hf.density he)

end Relaxation

end FengWangKac.Boltzmann
