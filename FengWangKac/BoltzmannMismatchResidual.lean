import FengWangKac.BoltzmannCenterIntegrated

/-! # The inverse-square weighted mismatch of pre- and postcollisional products -/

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
namespace Mismatch

open Approximation
variable {seq : ℕ → Velocity → ℝ}
variable {κ θ₁ ℓ α₀ α₁ ζ ζ₀ : ℝ} {σ₁ : ℕ → ℕ}

theorem measurable (hd : Measurable f) (γ : ℝ) : Measurable (remainder γ f) := by
  have ha : Measurable after := continuous_outgoing.measurable
  have hs := continuous_speed.measurable
  have hm : Measurable (product f f) := (hd.comp measurable_fst).mul (hd.comp measurable_snd)
  have h₁ := hm.comp (measurable_fst : Measurable (fun x : Event => x.1))
  have h₂ := hm.comp ha
  exact ((measurable_const.div (hs.comp measurable_fst)).pow_const (2:ℕ)).mul
    (((h₁.sub h₂).pow_const (2:ℕ)).div (h₁.add h₂))

def diss (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  ∫ x, remainder 1 f x ∂(full b γ).law

theorem diss_nonneg (b : Angular) (γ : ℝ) (hf : PositiveDensity f) :
    0 ≤ diss b γ f := integral_nonneg (remainder_nonneg hf 1)

theorem scale (γ : ℝ) (f : Velocity → ℝ) :
    remainder γ f = fun x => γ^2 * remainder 1 f x := by
  funext x
  simp only [remainder,div_eq_mul_inv]
  ring

theorem integrable (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) (d : ℝ) :
    Integrable (remainder d f) (full b γ).law := by
  refine grazing_integrable (m₀ := 1) hb hf.bounds.decay hγ (measurable hf.continuous.measurable d)
    (by positivity : 0 ≤ 4*d^2*C^2*L^2) (fun x => ?_)
  rw [abs_of_nonneg (remainder_nonneg hf.density _ _)]
  exact remainder_bound hf d _ _

theorem residual_limit (hf : PositiveDensity f)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) (x : Event) :
    Tendsto (fun n => remainder 1 (seq n) x) atTop (𝓝 (remainder 1 f x)) := by
  have hp (p : Pair) : Tendsto (fun n => product (seq n) (seq n) p)
      atTop (𝓝 (product f f p)) := (ht p.1).mul (ht p.2)
  exact ((((hp x.1).sub (hp (after x))).pow 2).div ((hp x.1).add (hp (after x)))
    (add_pos (product_pos hf _) (product_pos hf _)).ne').const_mul _

end Mismatch
end Fisher
end FengWangKac.Boltzmann
