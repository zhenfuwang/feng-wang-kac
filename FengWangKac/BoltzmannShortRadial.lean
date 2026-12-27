import FengWangKac.BoltzmannShortWeight

/-! # Radial interpolation for the logarithm and the velocity moment -/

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
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

theorem speed_radial (γ : ℝ) (hr : 0 < r) :
    r^2 * radialFactor γ r = (r^2) ^ (1-softOrder γ) := by
  rw [radialFactor_order γ hr,sub_eq_add_neg,Real.rpow_add (sq_pos_of_pos hr),Real.rpow_one]

theorem radial_log_near (hγ : VerySoft γ) (hp : speed p ^ 2 ≤ (pairSize p)⁻¹) :
    pairSize p ^ 2 * speed p ^ 2 * radialFactor γ (speed p) ≤ pairWeight γ p := by
  rcases (speed_nonneg p).eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
    exact (pairWeight_pos _ _).le
  have hs := pairSize_pos p
  rw [mul_assoc,speed_radial γ h]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _) hp
    (sub_nonneg.mpr hγ.order.2)) (sq_nonneg (pairSize p))).trans_eq ?_
  rw [Real.inv_rpow hs.le,← Real.rpow_neg hs.le,← Real.rpow_two,← Real.rpow_add hs,
    show 2 + -(1-softOrder γ) = 1+softOrder γ by ring]
  rfl

theorem radial_log_far (hγ : VerySoft γ) (hp : (pairSize p)⁻¹ ≤ speed p ^ 2) :
    pairSize p * radialFactor γ (speed p) ≤ pairWeight γ p := by
  have hs := pairSize_pos p
  have he : 0 < speed p := by
    by_contra! hx
    rw [le_antisymm hx (speed_nonneg p),zero_pow (by decide : 2 ≠ 0)] at hp
    exact (inv_pos.mpr hs).not_ge hp
  rw [radialFactor_order γ he]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hs)
    hp (neg_nonpos.mpr hγ.order.1)) hs.le).trans_eq ?_
  rw [Real.inv_rpow hs.le,Real.rpow_neg hs.le,inv_inv,pairWeight,
    Real.rpow_add hs,Real.rpow_one]

theorem radial_moment (hγ : VerySoft γ) (p : Pair) :
    (pairSize p ^ softOrder γ)^2 * speed p ^ 2 * radialFactor γ (speed p) ≤
      2 * pairWeight γ p := by
  rcases (speed_nonneg p).eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
    exact mul_nonneg two_pos.le (pairWeight_pos _ _).le
  have hs := pairSize_pos p
  have hx : speed p ^ 2 ≤ 2*pairSize p := by
    unfold pairSize
    linarith only [speed_sq p]
  rw [mul_assoc,speed_radial γ h]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _) hx
    (sub_nonneg.mpr hγ.order.2)) (sq_nonneg (pairSize p ^ softOrder γ))).trans ?_
  rw [Real.mul_rpow two_pos.le hs.le,mul_left_comm,← Real.rpow_two,← Real.rpow_mul hs.le,
    ← Real.rpow_add hs,show softOrder γ * 2 + (1-softOrder γ) = 1+softOrder γ by ring]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) (sub_le_self _ hγ.order.1)).trans_eq (Real.rpow_one _))
    (pairWeight_pos γ p).le

end FengWangKac.Boltzmann
