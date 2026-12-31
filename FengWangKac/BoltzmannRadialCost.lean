import FengWangKac.BoltzmannMismatchIntegrated

/-! # The radial square left by the Fisher completion -/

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
namespace Radial

open Approximation
variable {seq : ℕ → Velocity → ℝ}
variable {κ θ₁ ℓ α₀ α₁ ζ ζ₀ : ℝ} {σ₁ : ℕ → ℕ}
variable {p₁' p₂' z z' Y M N a₀ b₀ c₀ P₁ P₂ H₁ H₂ u₁ u₂ w₁ w₂ σ₀ ρ₁ δ₁ δ₂ B₁ B₂ A₀ : ℝ}

def ratio (a d : ℝ) := (a-d)/(a+d)

def square (a d r z : ℝ) := (a+d)/4*(z-2*r*ratio a d)^2

theorem exact_square (ha : 0 < a) (hd : 0 < d) (r z : ℝ) :
    -(a+d)/2*z^2+2*r*(a-d)*z = 2*(r^2*mismatch a d-square a d r z) := by
  unfold square ratio mismatch
  field_simp
  ring

def cost (γ : ℝ) (f : Velocity → ℝ) (x : Event) :=
  min (remainder 1 f x) (square (product f f (before x)) (product f f (after x))
    (γ/speed x.1) (component f (after x)-component f (before x)))

def diss (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  ∫ x, cost γ f x ∂(full b γ).law

theorem cost_nn (hf : PositiveDensity f) (γ : ℝ) (x : Event) : 0 ≤ cost γ f x :=
  le_min (remainder_nonneg hf _ _)
    (mul_nonneg (div_nonneg (add_pos (product_pos hf _) (product_pos hf _)).le
      (by norm_num)) (sq_nonneg _))

theorem diss_nn (b : Angular) (γ : ℝ) (hf : PositiveDensity f) : 0 ≤ diss b γ f :=
  integral_nonneg (cost_nn hf _)

theorem cost_meas (hf : Measurable f) (γ : ℝ) : Measurable (cost γ f) := by
  have ha : Measurable after := continuous_outgoing.measurable
  have hs : Measurable (logGradient f) :=
    (InnerProductSpace.toDual ℝ Velocity).symm.continuous.measurable.comp (measurable_fderiv _ _)
  have hr : Measurable (component f) :=
    continuous_inner.measurable.comp ((measurable_subtype_coe.comp measurable_incoming).prodMk
      ((hs.comp measurable_fst).sub (hs.comp measurable_snd)))
  have hm : Measurable (product f f) := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have hp := hm.comp (measurable_fst : Measurable (fun x : Event => x.1))
  have hq := hm.comp ha
  have hv := continuous_speed.measurable.comp (measurable_fst : Measurable (fun x : Event => x.1))
  exact (Mismatch.measurable hf 1).min (((hp.add hq).div_const _).mul
    ((((hr.comp ha).sub (hr.comp measurable_fst)).sub
      ((measurable_const.mul (measurable_const.div hv)).mul
      ((hp.sub hq).div (hp.add hq)))).pow_const (2:ℕ)))

theorem cost_int (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (cost γ f) (full b γ).law := by
  refine (Mismatch.integrable hf hb hγ 1).mono
    (cost_meas hf.continuous.measurable γ).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (cost_nn hf.density γ x),
    Real.norm_of_nonneg (remainder_nonneg hf.density 1 x)]
  exact min_le_left _ _

end Radial
end Fisher
end FengWangKac.Boltzmann
