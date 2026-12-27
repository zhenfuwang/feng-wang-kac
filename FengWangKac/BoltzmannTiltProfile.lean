import FengWangKac.BoltzmannLargeChanges
import FengWangKac.BoltzmannTiltApprox

/-! # A bounded collision profile with linear behavior at zero relative speed -/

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

/-- The radial factor of the retained rate at scattering angle θ. -/
def profile (γ r θ : ℝ) := min (r^γ) (r*(4*θ^3))

theorem profile_nonneg (γ : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ θ) :
    0 ≤ profile γ r θ :=
  le_min (Real.rpow_nonneg hr _) (by positivity)

theorem profile_linear_le (γ : ℝ) (hr : 0 ≤ r) (_ht : 0 ≤ θ) (hu : θ ≤ π) :
    profile γ r θ ≤ 16*r*θ^2 := by
  refine (min_le_right _ _).trans ?_
  have hv : 4*θ ≤ 16 := by linarith only [hu,pi_lt_four]
  calc
    _ = 4*θ*(r*θ^2) := by ring
    _ ≤ 16*(r*θ^2) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by ring

theorem radial_cubic (hr : 0 < r) (γ : ℝ) : r^γ * r^3 = r^(γ+3) := by
  rw [rpow_add hr,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast]

theorem profile_linear (hg : γ ≤ -2) (hr : 0 ≤ r) (hs : r ≤ 1/16)
    (ht : 0 ≤ θ) (hu : θ ≤ π) : profile γ r θ = r*(4*θ^3) := by
  rcases hr.eq_or_lt with h | h
  · rw [← h,zero_mul]
    exact min_eq_right (Real.rpow_nonneg le_rfl _)
  refine min_eq_right (le_of_mul_le_mul_right ?_ (sq_pos_of_pos h))
  have ht' : θ ≤ 4 := hu.trans pi_lt_four.le
  have hj := mul_le_mul (pow_le_pow_left₀ hr hs 3) (pow_le_pow_left₀ ht ht' 3)
    (by positivity) (by positivity)
  have hk := Real.rpow_le_rpow_of_exponent_nonpos h (by linarith only [hs] : r ≤ 1)
    (show γ+2 ≤ 0 by linarith only [hg])
  rw [one_rpow,rpow_add h,rpow_two] at hk
  nlinarith only [hj,hk]

theorem profile_full (hl : -3 ≤ γ) (hg : γ ≤ -2) (hr : 0 ≤ r)
    (_ht : 0 ≤ θ) (hu : θ ≤ π) (hd : 1 ≤ r*θ) :
    profile γ r θ = r^γ := by
  have hp : 0 < r := lt_of_le_of_ne hr (by rintro he; rw [← he,zero_mul] at hd; norm_num at hd)
  have hv := one_le_pow₀ hd (n := 3)
  rw [mul_pow] at hv
  refine min_eq_left (le_of_mul_le_mul_right ?_ (pow_pos hp 3))
  rw [radial_cubic hp]
  have h₁ : 1 ≤ 4*r := hd.trans (by
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left (hu.trans pi_lt_four.le) hr)
  have h₂ : r^(γ+3) ≤ 4*r := by
    rcases le_total r 1 with h | h
    · exact (rpow_le_one hr h (by linarith only [hl])).trans h₁
    have hh := rpow_le_rpow_of_exponent_le h (show γ+3 ≤ 1 by linarith only [hg])
    rw [rpow_one] at hh
    linarith only [hh,hr]
  nlinarith only [h₂,mul_le_mul_of_nonneg_left hv hr]

theorem profile_le (hl : -3 ≤ γ) (hg : γ ≤ -2) (hr : 0 ≤ r)
    (_ht : 0 ≤ θ) (hu : θ ≤ π) : profile γ r θ ≤ 4*θ^2 := by
  rcases le_total (r*θ) 1 with h | h
  · refine (min_le_right _ _).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg θ)]
  have hp : 0 < r := lt_of_le_of_ne hr (by rintro he; rw [← he,zero_mul] at h; norm_num at h)
  refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hp)
  have hh := one_le_pow₀ h (n := 2)
  rw [mul_pow] at hh
  rcases le_total r 1 with h₁ | h₁
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ?_
    refine le_of_mul_le_mul_right ?_ hp
    have hf := rpow_le_one hr h₁ (show 0 ≤ γ+3 by linarith only [hl])
    rw [← radial_cubic hp] at hf
    have hw : 1 ≤ 4*r := h.trans (by
      rw [mul_comm 4]
      exact mul_le_mul_of_nonneg_left (hu.trans pi_lt_four.le) hr)
    nlinarith only [hf,mul_le_mul hh hw (by norm_num) (by positivity)]
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ?_
  have hf := rpow_le_one_of_one_le_of_nonpos h₁ (show γ+2 ≤ 0 by linarith only [hg])
  rw [rpow_add hp,rpow_two] at hf
  nlinarith only [hf,hh]

end Tilt

end Matching

end FengWangKac.Boltzmann
