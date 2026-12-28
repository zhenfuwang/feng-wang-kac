import FengWangKac.BoltzmannRelaxationWeak

/-! # A signed integral estimate after reflection in the incoming axis -/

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

theorem reflection {P Q : Event → ℝ} (hi : Integrable P events) (hj : Integrable Q events)
    (he : ∀ p σ, P (p,σ) + P (p,mirror (incoming p) σ) ≤ Q (p,σ)) :
    2 * (∫ x, P x ∂events) ≤ ∫ x, Q x ∂events := by
  rw [integral_prod _ hi,integral_prod _ hj,← integral_const_mul]
  refine integral_mono_ae (hi.integral_prod_left.const_mul _) hj.integral_prod_left ?_
  filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with p hp hq
  have hm := mirror_preserving (incoming p)
  have hh := hm.integrable_comp_of_integrable hp
  have hh' : (∫ σ, P (p,mirror (incoming p) σ) ∂surface) = ∫ σ, P (p,σ) ∂surface :=
    hm.integral_comp' (fun σ => P (p,σ))
  have hl := integral_mono (hp.add hh) hq (he p)
  simpa only [Function.comp_apply,hh',← two_mul] using (integral_add hp hh).symm.trans_le hl

def raw (W : Rate) (f : Velocity → ℝ) (x : Event) :=
  W x * (product f f (before x) * collisionChange sixth x)

theorem raw_sum (ha : Axial W) (f : Velocity → ℝ) (p : Pair) (σ : Direction) :
    raw W f (p,σ) + raw W f (p,mirror (incoming p) σ) =
      product f f p * (W (p,σ) * mirrorSum (pairSum sixth) p σ) := by
  rw [raw,raw,ha]
  simp only [collisionChange,mirrorSum,pairSum,before,after]
  ring

theorem raw_integral (hf : LogSlice f c C a A L) (he : GoodCut b ε) (hγ : VerySoft γ) :
    Integrable (raw (cutoff b γ ε) f) events ∧
    (∫ v, sixth v * Q (cutoff b γ ε) f f v) =
      (1/2:ℝ) * ∫ x, raw (cutoff b γ ε) f x ∂events := by
  obtain ⟨hi,hh⟩ := cut_weak hf he hγ
  exact ⟨(cutoff b γ ε).pair.law_integrable.mp hi,
    hh.trans (congrArg ((1/2:ℝ) * ·) ((cutoff b γ ε).pair.law_integral _))⟩

end Relaxation

end FengWangKac.Boltzmann
