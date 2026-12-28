import FengWangKac.BoltzmannFisherLimit

/-! # Nonpositive production for the full soft potential operator -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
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

theorem production (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hs : SphereGap (unfolded b) Λ) (hg : γ^2 ≤ 4*Λ) :
    (∫ v, potential f v * softQ b γ f v) ≤ 0 := by
  have he := fun n => (stepSize_range zero_lt_one n).1
  have hr := tilt_limit b (π/2) γ hb.exponent.1 he (stepSize_limit 1)
  have hc := fun n => hb.tilted_cutoff (he n)
  have h₁ := test_limit hr (potential_test hf) hf.slice hb.folded hc hγ
  have h₂ := law_limit hr ((measurable_remainder hf γ).sub (measurable_dissipation hf))
    (balance_integrable hf hb.folded hγ)
  have h₃ := le_of_tendsto_of_tendsto' (h₁.const_mul 2) h₂ (fun n =>
    potential_bound hf (tilt_folded hb.folded hb.exponent.1 (he n) _) (hc n) hγ)
  have h₄ := h₃.trans (hs.balance hg hf hb.folded hγ)
  linarith only [h₄]

end Fisher

end FengWangKac.Boltzmann
