import FengWangKac.BoltzmannTiltProfileRatio

/-! # Additive control when the smaller speed is near the diagonal -/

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

theorem small_profile_gap (hγ : VerySoft γ) (hR : 1 ≤ R)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 0 ≤ d) (hv : |r-s| ≤ d)
    (ht : 0 ≤ θ) (hu : θ ≤ π) (hm : 32*R*r ≤ 1 ∨ 32*R*s ≤ 1) :
    profile γ r θ ≤ profile γ s θ + 16*d*θ^2 := by
  have hn := profile_nonneg γ hs ht
  by_cases hh : s ≤ 1/16
  · rw [profile_linear hγ.2 hs hh ht hu]
    have h₁ : r ≤ s+d := by linarith only [(abs_le.mp hv).2]
    have h₂ : 4*θ^3 ≤ 16*θ^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right (hu.trans pi_lt_four.le) (sq_nonneg θ)]
    refine (min_le_right _ _).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 4*θ^3 by positivity),
      mul_le_mul_of_nonneg_left h₂ hd]
  have h₁ : r ≤ d := by
    rcases hm with hp | hp
    · linarith only [hp,mul_le_mul_of_nonneg_right hR hr,hh,(abs_le.mp hv).1]
    linarith only [hp,mul_le_mul_of_nonneg_right hR hs,hh]
  refine (profile_linear_le γ hr ht hu).trans (le_add_of_nonneg_of_le hn ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (sq_nonneg _)

theorem profile_gap (hγ : VerySoft γ) (hR : 1 ≤ R) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : |r-s| ≤ d) (ht : 0 ≤ θ) (hu : θ ≤ π) :
    profile γ r θ ≤ exp (96*R*d)*(profile γ s θ + 16*d*θ^2) := by
  by_cases hh : 1 ≤ 32*R*r ∧ 1 ≤ 32*R*s
  · exact (profile_ratio hγ hR hd hr hs hh.1 hh.2 hv ht).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (exp_pos _).le)
  have hm : 32*R*r ≤ 1 ∨ 32*R*s ≤ 1 := by
    by_cases h : 1 ≤ 32*R*r
    · exact Or.inr (not_le.mp fun hs => hh ⟨h,hs⟩).le
    exact Or.inl (not_le.mp h).le
  have h := small_profile_gap hγ hR hr hs hd hv ht hu hm
  have hp := zero_le_one.trans hR
  exact h.trans (le_mul_of_one_le_left ((profile_nonneg γ hr ht).trans h)
    (one_le_exp_iff.mpr (by positivity)))

end Tilt

end Matching

end FengWangKac.Boltzmann
