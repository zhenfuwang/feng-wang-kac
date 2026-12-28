import FengWangKac.BoltzmannRelaxationOrdering

/-! # Dissipation for disparate energies and cancellation near zero speed -/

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

theorem Order.upper (h : Order p X₀ Y₀) (σ : Direction) :
    gain p σ ≤ 8 * X₀^4 * speed p ^ 2 * width p σ := by
  have hw := width_nonneg p σ
  have hy := pow_le_pow_left₀ h.small.le h.le 2
  have hs : Relaxation.total p ≤ 2 * X₀^2 := by linarith only [h.total,hy]
  have hk := (h.transverse σ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy
      (by positivity : 0 ≤ 4 * speed p ^ 2)) hw)
  unfold gain
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (sq_nonneg _) hw))
    (total_pos _).le).trans ?_
  exact (mul_le_mul hs hk (sq_nonneg _) (by positivity)).trans_eq (by ring)

theorem Order.gap (h : Order p X₀ Y₀) (hx : 8*Y₀ ≤ X₀) :
    4 * speed p ^ 2 * Y₀^2 - imbalance p ^ 2 ≤ -(X₀^4/2) := by
  have hy : Y₀^2 ≤ X₀^2/64 := by
    linarith only [pow_le_pow_left₀ (mul_nonneg (by norm_num) h.small.le) hx 2]
  have hr := pow_le_pow_left₀ (speed_nonneg _) h.speed_le 2
  have he : (7/8)*X₀^2 ≤ X₀^2-Y₀^2 := by linarith only [hy,sq_nonneg X₀]
  rw [h.difference]
  linarith only [mul_le_mul hr hy (sq_nonneg _) (sq_nonneg _),
    pow_le_pow_left₀ (by positivity) he 2,show 0 ≤ X₀^4 by positivity]

theorem Order.negative (h : Order p X₀ Y₀) (hx : 8*Y₀ ≤ X₀) (σ : Direction) :
    gain p σ ≤ -(X₀^6/2) * width p σ := by
  have hw := width_nonneg p σ
  have hk := sub_le_sub_right (h.transverse σ) (imbalance p ^ 2 * width p σ)
  rw [← sub_mul] at hk
  have hm := hk.trans (mul_le_mul_of_nonneg_right (h.gap hx) hw)
  refine (mul_le_mul_of_nonneg_left hm (total_pos p).le).trans ?_
  have he : X₀^2 ≤ Relaxation.total p := h.total.symm ▸ le_add_of_nonneg_right (sq_nonneg _)
  exact (mul_le_mul_of_nonpos_right he
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hw)).trans_eq
    (by ring)

end Relaxation

end FengWangKac.Boltzmann
