import FengWangKac.BoltzmannSoftRatio

/-! # Angular cancellation for the gain ratio and for its logarithm -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}

def reflectedGain (f : Velocity → ℝ) (p : Pair) (σ : Direction) :=
  gainRatio f (p,σ) - 1 + (gainRatio f (p,mirror (incoming p) σ) - 1)

def reflectedLog (f : Velocity → ℝ) (p : Pair) (σ : Direction) :=
  logIncrement f p σ + logIncrement f p (mirror (incoming p) σ)

theorem reflectedGain_eq (hf : PositiveDensity f) (p : Pair) (σ : Direction) :
    reflectedGain f p σ * product f f p = mirrorSum (product f f) p σ := by
  simp only [reflectedGain,gainRatio,after,before,mirrorSum,add_mul,sub_mul,one_mul,
    div_mul_cancel₀ _ (product_pos hf p).ne']

namespace RegularSlice

theorem gain_mirror (h : RegularSlice f a m L) (p : Pair) (σ : Direction) :
    |reflectedGain f p σ| ≤ softScale m L * speed p^2 * (1-dot (incoming p) σ) := by
  have he := (sq_pos_of_pos h.floor).trans_le (h.pair_lower p)
  rw [reflectedGain,h.gain_difference,h.gain_difference,← add_div,abs_div,abs_of_pos he]
  refine (div_le_div₀ ?_ (h.regular.product_mirror p σ) (sq_pos_of_pos h.floor)
    (h.pair_lower p)).trans_eq ?_
  · have hx := sub_nonneg.mpr (dot_le (incoming p) σ)
    positivity
  unfold softScale
  ring

theorem log_mirror (h : RegularSlice f a m L) (p : Pair) (σ : Direction) :
    |reflectedLog f p σ| ≤
      (softScale m L + softScale m L ^ 2) * speed p^2 * (1-dot (incoming p) σ) := by
  have h₁ := h.log_remainder p σ
  have h₂ := h.log_remainder p (mirror (incoming p) σ)
  rw [mul_pow,shift_square] at h₁ h₂
  rw [dot_mirror] at h₂
  have h₃ := h.gain_mirror p σ
  unfold reflectedGain at h₃
  unfold reflectedLog
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

theorem log_square (h : RegularSlice f a m L) (p : Pair) (σ : Direction) :
    logIncrement f p σ ^ 2 ≤
      softScale m L ^ 2 * speed p^4 * (1-dot (incoming p) σ)/2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h.log_increment p σ) 2
  rw [sq_abs,mul_pow,shift_square] at hh
  exact hh.trans_eq (by ring)

end RegularSlice

end FengWangKac.Boltzmann
