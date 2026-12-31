import FengWangKac.BoltzmannWFIWeights

/-! # Lipschitz control of the two energy weights along a collision sphere -/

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

def chord (p q : Pair) := ‖(incoming p:Velocity) - (incoming q:Velocity)‖

theorem chord_le (p q : Pair) : chord p q ≤ 2 := by
  simpa only [unit_norm,one_add_one_eq_two] using
    norm_sub_le (incoming p:Velocity) (incoming q:Velocity)

theorem center_le (p : Pair) : ‖center p‖ ≤ √(pairSize p) := by
  apply Real.le_sqrt_of_sq_le
  rw [pairSize,energy_eq]
  linarith only [sq_nonneg ‖center p‖,sq_nonneg (speed p)]

theorem contrast_abs (p : Pair) : |contrast p| ≤ pairSize p := by
  rw [contrast,pairSize,energy,abs_le]
  constructor <;> linarith only [sq_nonneg ‖p.1‖,sq_nonneg ‖p.2‖]

theorem contrast_change (hc : center q₀ = center p) (hr : speed q₀ = speed p) :
    |contrast p - contrast q₀| ≤ 2 * √(pairSize p) * speed p * chord p q₀ := by
  rw [contrast_eq,contrast_eq,hc,hr,← mul_sub,← inner_sub_right,abs_mul,
    abs_of_nonneg (mul_nonneg zero_le_two (speed_nonneg _))]
  have hi := (abs_real_inner_le_norm (center p)
    ((incoming p:Velocity) - (incoming q₀:Velocity))).trans
      (mul_le_mul_of_nonneg_right (center_le p) (norm_nonneg _))
  unfold chord
  linarith only [mul_le_mul_of_nonneg_left hi (speed_nonneg p)]

def price (p : Pair) := 2*pairSize p * √(pairSize p) * speed p

theorem price_nonneg (p : Pair) : 0 ≤ price p := by
  have := pairSize_pos p
  have := speed_nonneg p
  unfold price
  positivity

theorem bias_bound (p : Pair) : |bias p| ≤ price p := by
  have hc : |⟪center p,(incoming p:Velocity)⟫_ℝ| ≤ √(pairSize p) := by
    simpa only [unit_norm,mul_one] using (abs_real_inner_le_norm (center p)
      (incoming p:Velocity)).trans (mul_le_mul_of_nonneg_right (center_le p) (norm_nonneg _))
  have he : 0 ≤ energy p := by unfold energy; positivity
  have hr := speed_nonneg p
  rw [bias_eq,contrast_eq,abs_div,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2+energy p),
    abs_of_nonneg (by positivity : 0 ≤ 2*speed p),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := mul_le_mul (show 2+energy p ≤ 2*pairSize p by unfold pairSize; linarith) hc
    (abs_nonneg _) (mul_nonneg zero_le_two (pairSize_pos _).le)
  unfold price
  linarith only [mul_le_mul_of_nonneg_left hh hr]

end Weighted
end Fisher
end FengWangKac.Boltzmann
