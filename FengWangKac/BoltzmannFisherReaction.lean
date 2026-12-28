import FengWangKac.BoltzmannFisherCarrier

/-! # A transported first variation and its two-label symmetrization -/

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

/-- Pair contribution to the derivative in the first incoming velocity.
The last term differentiates the speed kernel. -/
def response (γ : ℝ) (f : Velocity → ℝ) (p q : Pair) :=
  (product f f q/2) • (parallel f q + carry (incoming q) (incoming p) (difference f q)) -
    product f f p • logGradient f p.1 +
    (γ / speed p * (product f f q - product f f p)) • (incoming p:Velocity)

def work (γ : ℝ) (f : Velocity → ℝ) (p q : Pair) :=
  2*⟪response γ f p q,logGradient f p.1⟫_ℝ -
    ‖logGradient f p.1‖^2 * (product f f q - product f f p)

def pairing (f : Velocity → ℝ) (p q : Pair) :=
  ⟪parallel f q,parallel f p⟫_ℝ + component f q * component f p +
    ⟪rotation f q,rotation f p⟫_ℝ

def pairedWork (γ : ℝ) (f : Velocity → ℝ) (p q : Pair) :=
  product f f q * pairing f p q - (product f f p + product f f q) *
    (‖logGradient f p.1‖^2 + ‖logGradient f p.2‖^2) +
    2*(γ/speed p)*(product f f q - product f f p)*component f p

theorem work_expand (γ : ℝ) (f : Velocity → ℝ) (p q : Pair) :
    work γ f p q = product f f q * ⟪parallel f q +
      carry (incoming q) (incoming p) (difference f q),logGradient f p.1⟫_ℝ -
      (product f f p + product f f q)*‖logGradient f p.1‖^2 +
      2*(γ/speed p)*(product f f q - product f f p) * ⟪(incoming p:Velocity),logGradient f p.1⟫_ℝ := by
  rw [work,response,inner_add_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  ring

theorem pairing_formula (f : Velocity → ℝ) (p q : Pair) :
    ⟪parallel f q + carry (incoming q) (incoming p) (difference f q),logGradient f p.1⟫_ℝ +
    ⟪parallel f q - carry (incoming q) (incoming p) (difference f q),logGradient f p.2⟫_ℝ =
      pairing f p q := by
  rw [inner_add_left,inner_sub_left,pairing,add_assoc ⟪parallel f q,parallel f p⟫_ℝ,
    component,component,rotation,rotation,← carry_dot]
  simp only [parallel,difference,inner_sub_right,inner_add_right]
  ring

theorem pairing_swap (f : Velocity → ℝ) (p q : Pair) : pairing f q p = pairing f p q := by
  rw [pairing,pairing,real_inner_comm (parallel f q),real_inner_comm (rotation f q),mul_comm]

end Fisher

end FengWangKac.Boltzmann
