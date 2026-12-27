import FengWangKac.BoltzmannTiltProfile

/-! # Relative variation of the radial profile away from the diagonal -/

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

theorem ratio_exp (hs : 0 < s) (hx : 1 ≤ 32*R*s) (hr : r ≤ s+d)
    (hd : 0 ≤ d) : r/s ≤ exp (32*R*d) := by
  rw [div_le_iff₀ hs]
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (32*R*d)) hs.le
  linarith only [hh,hr,mul_le_mul_of_nonneg_right hx hd]

theorem profile_ratio (hγ : VerySoft γ) (hR : 1 ≤ R) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : 1 ≤ 32*R*r) (hs' : 1 ≤ 32*R*s)
    (hv : |r-s| ≤ d) (ht : 0 ≤ θ) :
    profile γ r θ ≤ exp (96*R*d) * profile γ s θ := by
  have hp : 0 < r := lt_of_le_of_ne hr (by rintro h; rw [← h,mul_zero] at hr'; norm_num at hr')
  have hq : 0 < s := lt_of_le_of_ne hs (by rintro h; rw [← h,mul_zero] at hs'; norm_num at hs')
  have hn : 0 ≤ R := zero_le_one.trans hR
  have he : 1 ≤ exp (96*R*d) := one_le_exp_iff.mpr (by positivity)
  have h₁ : r ≤ exp (96*R*d)*s := by
    rw [← div_le_iff₀ hq]
    refine (ratio_exp hq hs' (by linarith only [(abs_le.mp hv).2]) hd).trans ?_
    exact exp_le_exp.mpr (by linarith only [mul_nonneg hn hd])
  have h₂ : r^γ ≤ exp (96*R*d)*s^γ := by
    rcases le_total s r with h | h
    · exact (Real.rpow_le_rpow_of_exponent_nonpos hq h hγ.nonpos).trans
        (le_mul_of_one_le_left (rpow_nonneg hs _) he)
    have hh := ratio_exp hp hr' (by linarith only [(abs_le.mp hv).1] : s ≤ r+d) hd
    have hv' := Real.rpow_le_rpow_of_exponent_le ((one_le_div hp).mpr h)
      (show -γ ≤ 3 by linarith only [hγ.1])
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hv'
    have hj := hv'.trans (pow_le_pow_left₀ (div_nonneg hs hr) hh 3)
    rw [Real.div_rpow hs hr,Real.rpow_neg hs,Real.rpow_neg hr,inv_div_inv,
      ← Real.exp_nat_mul,show ((3:ℕ):ℝ)*(32*R*d) = (96:ℝ)*R*d by norm_num; ring] at hj
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hq γ)).mp hj
  rw [profile,profile,mul_min_of_nonneg _ _ (exp_pos _).le]
  refine le_min ((min_le_left _ _).trans h₂) ((min_le_right _ _).trans ?_)
  rw [← mul_assoc (exp _)]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

end Tilt

end Matching

end FengWangKac.Boltzmann
