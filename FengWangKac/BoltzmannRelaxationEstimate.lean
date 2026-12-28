import FengWangKac.BoltzmannRelaxationBudget

/-! # A uniform ordered-pair bound for all relative speeds -/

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

theorem Threshold.absorb (ht : Threshold γ A R) (ha : 0 ≤ A)
    (hγ : VerySoft γ) (h : Order p X₀ Y₀) (hx : 8*Y₀ ≤ X₀) :
    -(speed p ^ γ * (X₀^6/2)) ≤ 2*A*R^3 - 2*A*X₀^3 := by
  rcases le_total X₀ R with hr | hr
  · have hs := speed_nonneg p
    exact le_trans (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.large.le hr 3) (by positivity)))
  have hR := zero_lt_one.trans_le ht.one
  linarith only [ht.dominates hγ hr (h.speed_pos hx) h.speed_le,
    show 0 ≤ A*R^3 by positivity]

theorem ordered (ht : Threshold γ A R) (ha : 0 ≤ A) (hγ : VerySoft γ)
    (h : Order p X₀ Y₀) (σ : Direction) :
    speed p ^ γ * gain p σ ≤ budget A R X₀ Y₀ (speed p ^ (γ+2)) * width p σ := by
  have hw := width_nonneg p σ
  have hs := speed_nonneg p
  have hv := Real.rpow_nonneg hs γ
  have h₀ := budget_lower ha h.small.le h.le R (speed p ^ (γ+2))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₀ hw)
  rcases le_total (8*Y₀) X₀ with hx | hx
  · refine (mul_le_mul_of_nonneg_left (h.negative hx σ) hv).trans ?_
    rw [← mul_assoc,mul_neg]
    exact mul_le_mul_of_nonneg_right ((ht.absorb ha hγ h hx).trans
      (sub_le_sub_right (le_add_of_nonneg_right (mul_nonneg (by norm_num)
        (charge_nonneg h.large.le _ _))) _)) hw
  refine (mul_le_mul_of_nonneg_left (h.upper σ) hv).trans ?_
  rw [← mul_assoc,mul_left_comm (speed p ^ γ)]
  refine mul_le_mul_of_nonneg_right ?_ hw
  refine (mul_le_mul_of_nonneg_left (cancel_speed γ hs) (by positivity)).trans ?_
  linarith only [comparable h.large.le hx (speed p ^ (γ+2)),ht.allowance ha h.large.le]

end Relaxation

end FengWangKac.Boltzmann
