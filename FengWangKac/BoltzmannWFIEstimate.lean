import FengWangKac.BoltzmannWFIVariation
import FengWangKac.BoltzmannWFISplit

/-! # Directional weight errors in terms of the sum of the score norms -/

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
namespace Weighted

def size (f : Velocity → ℝ) (p : Pair) := ‖logGradient f p.1‖ + ‖logGradient f p.2‖

theorem size_nonneg (f : Velocity → ℝ) (p : Pair) : 0 ≤ size f p := add_nonneg
  (norm_nonneg _) (norm_nonneg _)

theorem scoreSq_nonneg (f : Velocity → ℝ) (p : Pair) : 0 ≤ scoreSq f p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem size_sq (f : Velocity → ℝ) (p : Pair) : size f p^2 ≤ 2 * scoreSq f p := by
  unfold size scoreSq
  linarith only [sq_nonneg (‖logGradient f p.1‖ - ‖logGradient f p.2‖)]

theorem slope_size (f : Velocity → ℝ) (hc : center q₀ = center p) (hr : speed q₀ = speed p)
    (he : energy q₀ = energy p) :
    |slopeError f p q₀| ≤ 3 * price p * chord p q₀ * size f p := by
  have h₀ : 0 ≤ size f p := size_nonneg _ _
  have hd : 0 ≤ chord p q₀ := norm_nonneg _
  have hn := price_nonneg p
  obtain ⟨hb,hl,ha⟩ := weights_change hc hr he
  have hs : ‖parallel f p‖ ≤ size f p := norm_add_le _ _
  have hi (v : Velocity) := (abs_real_inner_le_norm v (parallel f p)).trans
    (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  have hj := hi (incoming p)
  rw [unit_norm,one_mul] at hj
  have ht : |component f p| ≤ size f p := by
    have hh := abs_real_inner_le_norm (incoming p:Velocity) (difference f p)
    rw [unit_norm,one_mul] at hh
    exact hh.trans (norm_sub_le _ _)
  unfold slopeError
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  refine (add_le_add (add_le_add (mul_le_mul ha ht (abs_nonneg _) (by positivity))
    (mul_le_mul hl hj (abs_nonneg _) (by positivity))) (mul_le_mul hb
      (hi ((incoming p:Velocity)-(incoming q₀:Velocity))) (abs_nonneg _) hn)).trans_eq ?_
  unfold chord
  ring

theorem transport_size (f : Velocity → ℝ) (hc : center q₀ = center p)
    (hr : speed q₀ = speed p) (he : energy q₀ = energy p) :
    |transportError f p q₀| ≤ 9 * price p * chord p q₀ * scoreSq f p := by
  have h₀ : 0 ≤ size f p := size_nonneg _ _
  have hd : 0 ≤ chord p q₀ := norm_nonneg _
  have hn := price_nonneg p
  obtain ⟨hb,hl,ha⟩ := weights_change hc hr he
  have hs : ‖parallel f p‖ ≤ size f p := norm_add_le _ _
  have hx : ‖difference f p‖ ≤ size f p := norm_sub_le _ _
  have hi {v : Velocity} {y : ℝ} (hv : ‖v‖ ≤ y * size f p) (hy : 0 ≤ y) :
      |⟪v,parallel f p⟫_ℝ| ≤ y * (2 * scoreSq f p) := by
    refine (abs_real_inner_le_norm v (parallel f p)).trans
      ((mul_le_mul hv hs (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (size_sq f p) hy
  have hj := hi (show ‖difference f p‖ ≤ 1 * size f p by simpa using hx) zero_le_one
  have ht := hi ((carry_change (incoming p) (incoming q₀) (difference f p)).trans
    (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 3 * chord p q₀))) (by positivity)
  unfold transportError
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_sub_comm (averageW q₀),abs_sub_comm (bias q₀),
    abs_of_nonneg (scoreSq_nonneg f p)]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (scoreSq_nonneg _ _))
    (mul_le_mul hl hj (abs_nonneg _) (by positivity))) (mul_le_mul hb ht (abs_nonneg _) hn)).trans_eq ?_
  unfold chord
  ring

end Weighted
end Fisher
end FengWangKac.Boltzmann
