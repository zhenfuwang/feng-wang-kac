import FengWangKac.BoltzmannTiltUpdateCap
import FengWangKac.BoltzmannTiltTail

/-! # Reducing the pair likelihood outside the energy ball while preserving a floor -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

def discount (B R : ℝ) (p : Pair) := 4*B * max 0 (energy p - R^2)

def core (P : Pair → ℝ) (B R : ℝ) (p : Pair) := max (1/2) (P p * exp (-discount B R p))

theorem discount_nonneg (hb : 1 ≤ B) (R : ℝ) (p : Pair) : 0 ≤ discount B R p := by
  have hp := zero_le_one.trans hb
  exact mul_nonneg (by positivity) (le_max_left _ _)

theorem discount_tail (hb : 1 ≤ B) (R : ℝ) (p : Pair) :
    discount B R p ≤ 4*B*pairTail R p := by
  have hp := zero_le_one.trans hb
  unfold discount pairTail
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split
  · exact max_le (pairSize_pos p).le (by unfold pairSize; linarith only [sq_nonneg R])
  · next h => exact max_le le_rfl (sub_nonpos.mpr (not_lt.mp h))

theorem core_floor (P : Pair → ℝ) (B R : ℝ) (p : Pair) : 1/2 ≤ core P B R p := le_max_left _ _

theorem core_pos (P : Pair → ℝ) (B R : ℝ) (p : Pair) : 0 < core P B R p :=
  lt_of_lt_of_le (by norm_num) (core_floor _ _ _ _)

theorem core_le (hb : 1 ≤ B) (hp : 1/2 ≤ P p₀) (R : ℝ) : core P B R p₀ ≤ P p₀ :=
  max_le hp (mul_le_of_le_one_right (by linarith only [hp])
    (exp_le_one_iff.mpr (neg_nonpos.mpr (discount_nonneg hb R p₀))))

theorem core_inside (hp : 1/2 ≤ P p₀) (he : energy p₀ ≤ R^2) (B : ℝ) :
    core P B R p₀ = P p₀ := by
  rw [core,discount,max_eq_left (sub_nonpos.mpr he),mul_zero,neg_zero,exp_zero,mul_one,
    max_eq_right hp]

theorem core_outside (hb : 1 ≤ B) (hr : 1 ≤ R) (hu : P p₀ ≤ exp (B * pairSize p₀))
    (he : 2*R^2 ≤ energy p₀) : core P B R p₀ = 1/2 := by
  unfold core discount
  rw [← neg_mul]
  exact max_eq_left (far_discount hb hr he hu)

theorem core_log (hb : 1 ≤ B) (hp : 0 < P p₀) (R : ℝ) :
    log (P p₀) - log (core P B R p₀) ≤ 4*B*pairTail R p₀ := by
  have h := log_le_log (mul_pos hp (exp_pos (-discount B R p₀)))
    (show P p₀ * exp (-discount B R p₀) ≤ core P B R p₀ from le_max_right _ _)
  rw [log_mul hp.ne' (exp_pos _).ne',log_exp] at h
  linarith only [h,discount_tail hb R p₀]

theorem core_symm (hs : ∀ p, P p.swap = P p) (B R : ℝ) (p : Pair) :
    core P B R p.swap = core P B R p := by
  have he : energy p.swap = energy p := add_comm _ _
  simp only [core,discount,hs,he]

end Tilt

end Matching

end FengWangKac.Boltzmann
