import FengWangKac.BoltzmannHSEcpPressure

/-! # A positive telescoping kernel at the critical exponent -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open CapMass
namespace Kato

variable {j k N : ℕ} {d₀' K₀ K₁ R₁ ξ₁ : ℝ}
open Interior
def smooth (κ r : ℝ) (z : Velocity) := square r z ^ (-(κ/2))

theorem smooth_nonneg (hr : 0 < r) (κ : ℝ) (z : Velocity) :
    0 ≤ smooth κ r z :=
  Real.rpow_nonneg (square_pos hr _).le _

theorem smooth_le (hr : 0 < r) (hk : 0 < κ) (z : Velocity) :
    smooth κ r z ≤ (max r ‖z‖)^(-κ) := by
  have hp : 0 < max r ‖z‖ := hr.trans_le (le_max_left _ _)
  have hh : max r ‖z‖ ^ 2 ≤ square r z := by
    rcases le_total r ‖z‖ with h|h
    · rw [max_eq_right h,square]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h,square]; exact le_add_of_nonneg_right (sq_nonneg _)
  refine (Real.rpow_le_rpow_of_nonpos (pow_pos hp 2) hh (by linarith : -(κ/2) ≤ 0)).trans_eq ?_
  rw [← Real.rpow_two,← Real.rpow_mul hp.le,show (2:ℝ)* -(κ/2) = -κ by ring]

theorem normalized (hr : 0 < r) (κ : ℝ) (z : Velocity) :
    r^(-κ) * (r^2/square r z)^(κ/2) = smooth κ r z := by
  have hx := square_pos hr z
  rw [Real.div_rpow (sq_nonneg _) hx.le,← Real.rpow_two,← Real.rpow_mul hr.le,
    show (2:ℝ)*(κ/2) = κ by ring,Real.rpow_neg hr.le,smooth,Real.rpow_neg hx.le]
  field_simp

theorem smooth_step (hr : 0 < r) (hk : 2 ≤ κ) (z : Velocity) :
    smooth κ r z * (r^2 / square r z) ≤
      2 * (smooth κ r z - smooth κ (2*r) z) := by
  have hx := square_pos hr z
  have hy := square_pos (show 0 < 2*r by positivity) z
  have hxy : square r z ≤ square (2*r) z := by unfold square; nlinarith
  have hq : smooth κ (2*r) z ≤ smooth κ r z * (square r z / square (2*r) z) := by
    rw [smooth,smooth,Real.rpow_neg hy.le,Real.rpow_neg hx.le,← div_eq_inv_mul]
    rw [← mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hx (κ/2)),← div_eq_mul_inv,
      mul_div_cancel₀ _ (by positivity : square r z ^ (κ/2) ≠ 0),← Real.div_rpow hx.le hy.le]
    exact Real.rpow_le_self_of_le_one (by positivity) ((div_le_one hy).mpr hxy)
      (by linarith)
  have ht : r^2 / square r z ≤ 2 * (1 - square r z / square (2*r) z) := by
    rw [one_sub_div hy.ne',← mul_div_assoc,div_le_div_iff₀ hx hy]
    unfold square
    nlinarith [sq_nonneg (r*‖z‖),sq_nonneg (r^2)]
  linarith only [hq,mul_le_mul_of_nonneg_left ht (smooth_nonneg hr κ z)]

theorem kernel_step (hr : 0 < r) (hk : 2 ≤ κ) (hu : κ ≤ 3) (hn : 3 ≤ n) (z : Velocity) :
    r^(-κ) * (r^2 / square r z)^n ≤
      2 * (smooth κ r z - smooth κ (2*r) z) := by
  have hx := square_pos hr z
  refine le_trans ?_ (smooth_step hr hk z)
  rw [← normalized hr κ z,mul_assoc,← Real.rpow_add_one (by positivity :
    r^2 / square r z ≠ 0),← Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by positivity)
    ((div_le_one hx).mpr (le_add_of_nonneg_right (sq_nonneg _))) ?_) (by positivity)
  have hn' : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  linarith

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
