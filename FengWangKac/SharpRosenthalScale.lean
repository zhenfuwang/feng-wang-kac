import FengWangKac.SharpRosenthalBinomial

/-!
# Constants for the pair moment inequality
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp.Rosenthal

def pairMomentScale (r : ℕ) :=
  4^(2*r) * (3 * momentScale r ^ 2) * (4^r + 16^r * 4)

def pairScale (r : ℕ) := pairMomentScale r ^ ((↑(2*r) : ℝ)⁻¹)

theorem pairMomentScale_pos (r : ℕ) : 0 < pairMomentScale r := by
  have hm := momentScale_pos r
  unfold pairMomentScale
  positivity

theorem pairScale_pos (r : ℕ) : 0 < pairScale r :=
  Real.rpow_pos_of_pos (pairMomentScale_pos r) _

variable {r : ℕ} {m K u v A : ℝ}

theorem moment_scale (hK : 0 ≤ K) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hvu : v ≤ 4*u) (r : ℕ) :
    4^(2*r) * (3 * momentScale r ^ 2 * ((m^2*v)^r + (16*K)^r * (m^2*v))) ≤
      pairMomentScale r * ((m^2*u)^r + K^r * (m^2*u)) := by
  have h₁ := pow_le_pow_left₀ (mul_nonneg (sq_nonneg m) hv)
    (mul_le_mul_of_nonneg_left hvu (sq_nonneg m)) r
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hvu (sq_nonneg m)) (by positivity : 0 ≤ (16*K)^r)
  unfold pairMomentScale
  rw [← mul_assoc,mul_assoc _ (4^r + 16^r*4)]
  refine mul_le_mul_of_nonneg_left (le_trans (add_le_add h₁ h₂) ?_) (by positivity)
  rw [show m^2 * (4*u) = 4 * (m^2*u) by ring,mul_pow 4,mul_pow 16,add_mul,mul_add,mul_add]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) ((le_of_eq (by ring)).trans
    (le_add_of_nonneg_left (by positivity)))

theorem moment_root (hr : 0 < r) (hm : 0 ≤ m) (hK : 0 ≤ K) (hu : 0 ≤ u) (hA : 0 ≤ A)
    (h : A ≤ pairMomentScale r * ((m^2*u)^r + K^r * (m^2*u))) :
    A ^ ((↑(2*r) : ℝ)⁻¹) ≤
      pairScale r * (m * √u + √K * (m^2 * u) ^ ((↑(2*r) : ℝ)⁻¹)) := by
  have hq : 0 < 2*r := by omega
  refine root_bound hq hA (pairMomentScale_pos _).le (by positivity) (by positivity) ?_
  rw [mul_pow m,mul_pow (√K),← Real.rpow_natCast ((m^2*u) ^ ((↑(2*r) : ℝ)⁻¹)),
    Real.rpow_inv_rpow (by positivity) (by positivity : (↑(2*r) : ℝ) ≠ 0),
    pow_mul,pow_mul,pow_mul,sq_sqrt hu,sq_sqrt hK,← mul_pow]
  exact h

end FengWangKac.Sharp.Rosenthal
