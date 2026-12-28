import FengWangKac.BoltzmannRelaxationMask

/-! # Compensation for slow collisions by the uniform bound on the third moment -/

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

def compensation (p : Pair) := 1 + speed p^3

theorem comp_pos (p : Pair) : 0 < compensation p :=
  add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (speed_nonneg _) _)

theorem comp_lower (hγ : VerySoft γ) (hr : 0 < speed p) :
    1 ≤ compensation p * speed p ^ γ := by
  have hp := Real.rpow_nonneg hr.le γ
  rw [compensation,add_mul,one_mul]
  rcases le_total (speed p) 1 with h | h
  · have h₁ := Real.rpow_le_rpow_of_nonpos hr h hγ.nonpos
    rw [Real.one_rpow] at h₁
    exact h₁.trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hr.le _) hp))
  refine le_add_of_nonneg_of_le hp ?_
  rw [← Real.rpow_natCast,← Real.rpow_add hr]
  exact Real.one_le_rpow h (by push_cast; linarith only [hγ.1])

theorem Order.comp_bound (h : Order p X₀ Y₀) :
    compensation p ≤ 9 * (X₀^3 + Y₀^3) := by
  have hh := pow_le_pow_left₀ zero_le_one (h.lower.trans h.le) 3
  unfold compensation
  linarith only [hh,pow_nonneg h.small.le 3,pow_le_pow_left₀ (speed_nonneg _) h.speed_le 3]

theorem comp_bound (p : Pair) :
    compensation p ≤ 9 * (bracket p.1^3 + bracket p.2^3) := by
  rcases le_total (bracket p.2) (bracket p.1) with h | h
  · exact Order.comp_bound ⟨h,Or.inl ⟨rfl,rfl⟩⟩
  rw [add_comm]
  exact Order.comp_bound ⟨h,Or.inr ⟨rfl,rfl⟩⟩

theorem reverse_comp (x : Event) : compensation (reversal x).1 = compensation x.1 := by
  change compensation (reverse x).1 = _
  unfold reverse
  split_ifs <;> simp [compensation]

theorem reverse_cosine (x : Event) : cosine (reversal x).1 (reversal x).2 = cosine x.1 x.2 := by
  change cosine (reverse x).1 (reverse x).2 = _
  unfold reverse
  split_ifs with h
  · rfl
  exact cosine_reverse h _

end Relaxation

end FengWangKac.Boltzmann
