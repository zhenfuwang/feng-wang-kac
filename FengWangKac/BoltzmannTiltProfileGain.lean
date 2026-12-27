import FengWangKac.BoltzmannTiltGainGap

/-! # A mixed relative and additive comparison for the retained gain -/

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

def variationFactor (L R d : ℝ) := exp ((96+11*L)*R*d)
def diagonalFactor (L : ℝ) := 16*exp (2*L)

theorem variationFactor_one (hl : 0 ≤ L) (hr : 0 ≤ R) (hd : 0 ≤ d) :
    1 ≤ variationFactor L R d := one_le_exp_iff.mpr (by positivity)

theorem weighted_profile (hγ : VerySoft γ) (hR : 1 ≤ R) (hl : 0 ≤ L) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : |r-s| ≤ d) (ht : 0 ≤ θ) (hu : θ ≤ π)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a ≤ exp (11*L*R*d)*b)
    (ha' : 32*R*r ≤ 1 → a ≤ exp (2*L)) (hb' : 32*R*s ≤ 1 → b ≤ exp (2*L)) :
    profile γ r θ * a ≤ variationFactor L R d *
      (profile γ s θ * b + diagonalFactor L * d * θ^2) := by
  have h₀ := zero_le_one.trans hR
  have h₁ := profile_nonneg γ hr ht
  have h₂ := profile_nonneg γ hs ht
  have hp : 1 ≤ exp (96*R*d) := one_le_exp_iff.mpr (by positivity)
  have hq : 1 ≤ exp (11*L*R*d) := one_le_exp_iff.mpr (by positivity)
  rw [variationFactor,show (96+11*L)*R*d = 96*R*d + 11*L*R*d by ring,exp_add]
  by_cases hh : 1 ≤ 32*R*r ∧ 1 ≤ 32*R*s
  · have hi := profile_ratio hγ hR hd hr hs hh.1 hh.2 hv ht
    refine (mul_le_mul hi he ha (h₁.trans hi)).trans ?_
    rw [mul_mul_mul_comm (exp _) (profile _ _ _) (exp _) b]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (by unfold diagonalFactor; positivity)) (by positivity)
  have hm : 32*R*r ≤ 1 ∨ 32*R*s ≤ 1 := by
    by_cases h : 1 ≤ 32*R*r
    · exact Or.inr (not_le.mp fun hs => hh ⟨h,hs⟩).le
    exact Or.inl (not_le.mp h).le
  have h₃ : a ≤ exp (11*L*R*d)*exp (2*L) := by
    rcases hm with h|h
    · exact (ha' h).trans (le_mul_of_one_le_left (exp_pos _).le hq)
    exact he.trans (mul_le_mul_of_nonneg_left (hb' h) (exp_pos _).le)
  have hi := small_profile_gap hγ hR hr hs hd hv ht hu hm
  refine (mul_le_mul_of_nonneg_right hi ha).trans ?_
  rw [add_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left he h₂)
    (mul_le_mul_of_nonneg_left h₃ (by positivity))).trans ?_
  rw [mul_assoc (exp (96*R*d))]
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left ?_ hp)
  · unfold diagonalFactor
    ring
  unfold diagonalFactor
  positivity

end Tilt

end Matching

end FengWangKac.Boltzmann
