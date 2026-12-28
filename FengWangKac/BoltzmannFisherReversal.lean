import FengWangKac.BoltzmannFisherExchange

/-! # Reversal of the transported variation and completion of the radial square -/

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

theorem channel_difference (f : Velocity → ℝ) (p q : Pair) :
    2*pairing f p q = 2*(‖logGradient f p.1‖^2 + ‖logGradient f p.2‖^2) +
      2*(‖logGradient f q.1‖^2 + ‖logGradient f q.2‖^2) -
      (‖parallel f q - parallel f p‖^2 + (component f q - component f p)^2 +
        ‖rotation f q - rotation f p‖^2) := by
  rw [← channels,← channels,pairing,norm_sub_sq_real,norm_sub_sq_real]
  ring

theorem reversal_identity (γ : ℝ) (f : Velocity → ℝ) (p q : Pair)
    (hr : speed q = speed p) :
    pairedWork γ f p q + pairedWork γ f q p =
      -(product f f p + product f f q)/2 *
        (‖parallel f q - parallel f p‖^2 + (component f q - component f p)^2 +
          ‖rotation f q - rotation f p‖^2) +
      2*(γ/speed p)*(product f f p - product f f q)*(component f q - component f p) := by
  rw [pairedWork,pairedWork,hr,pairing_swap f p q]
  linarith only [congrArg (fun t => (product f f p + product f f q)*t)
    (channel_difference f p q)]

theorem radial_square (ha : 0 < a) (hd : 0 < d) (r s : ℝ) :
    -(a+d)/2 * s^2 + 2*r*(a-d)*s ≤ 2*(r^2*mismatch a d) := by
  rw [mismatch,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (add_pos ha hd)]
  linarith only [sq_nonneg ((a+d)*s-2*r*(a-d))]

theorem reversal_bound (γ : ℝ) (hf : PositiveDensity f) (x : Event) :
    pairedWork γ f (before x) (after x) + pairedWork γ f (after x) (before x) ≤
      2*(remainder γ f x - dissipation f x) := by
  have hr : speed (after x) = speed (before x) := speed_outgoing _ _
  have hp := product_pos hf (before x)
  have hq := product_pos hf (after x)
  rw [reversal_identity _ _ _ _ hr,norm_sub_rev (rotation f (after x)),remainder,dissipation]
  change _ ≤ 2 * ((γ/speed (before x))^2 *
    mismatch (product f f (before x)) (product f f (after x)) -
    (product f f (before x)+product f f (after x))/4 *
      ‖rotation f (before x) - rotation f (after x)‖^2)
  linarith only [radial_square hp hq (γ/speed (before x)) (component f (after x)-component f (before x)),
    mul_nonneg (add_pos hp hq).le (sq_nonneg ‖parallel f (after x)-parallel f (before x)‖)]

end Fisher

end FengWangKac.Boltzmann
