import FengWangKac.BoltzmannHSLkRadial

/-! # Absorption of polynomial recoil by the radial drift -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


def drain (n : ℕ) (s X : ℝ) := shape n s (X ^ 2) / X ^ 3

theorem drain_pos (hs : 0 ≤ s) (hx : 0 < X) (n : ℕ) : 0 < drain n s X :=
  div_pos (shape_pos hs (pow_pos hx 2) n) (pow_pos hx 3)

def residual (n : ℕ) (K η : ℝ) := K * ((K / η) ^ 2) ^ (n + 10)

theorem residual_pos (hK : 0 < K) (hη : 0 < η) (n : ℕ) : 0 < residual n K η := by
  unfold residual
  positivity

theorem drain_small (hs : 0 ≤ s) (hx : 1 ≤ X) (hK : 0 < K) (hη : 0 < η)
    (n : ℕ) :
    drain n s X * (K / X) ≤
      η * drain n s X + residual n K η / (1 + s)^2 := by
  have hx' := zero_lt_one.trans_le hx
  have hm := drain_pos hs hx' n
  have hR := residual_pos hK hη n
  rcases le_total (K / η) X with he | he
  · have hh : K / X ≤ η := (div_le_iff₀ hx').mpr
      (((div_le_iff₀ hη).mp he).trans_eq (mul_comm _ _))
    rw [mul_comm η]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hh hm.le) (by positivity)
  have hd : drain n s X ≤ ((K / η) ^ 2) ^ (n + 10) / (1 + s) ^ 2 := by
    refine (div_le_self (shape_pos hs (pow_pos hx' 2) n).le
      (one_le_pow₀ (n := 3) hx)).trans ?_
    exact (shape_time hs (one_le_pow₀ hx) n).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg X)
        (pow_le_pow_left₀ hx'.le he 2) _) (sq_nonneg _))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact (mul_le_mul hd (div_le_self hK.le hx) (by positivity)
    (by positivity)).trans_eq (by unfold residual; ring)

def row (n : ℕ) (s α η K X Y r : ℝ) :=
  drain n s X * (η * (Y ^ 2 + (r ^ (α + 2)) ^ 2) + K * Y ^ 2 / X - 1 / 100)

def paid (n : ℕ) (s α η K X Y r : ℝ) :=
  drain n s X * (2 * η * (Y ^ 2 + (r ^ (α + 2)) ^ 2) - 1 / 100) +
    residual n K η / (1 + s) ^ 2 * Y ^ 2

theorem row_le (hs : 0 ≤ s) (hx : 1 ≤ X) (hK : 0 < K) (hη : 0 < η)
    (n : ℕ) (Y r α : ℝ) :
    row n s α η K X Y r ≤ paid n s α η K X Y r := by
  have hp := drain_pos hs (zero_lt_one.trans_le hx) n
  unfold row paid
  rw [show K * Y ^ 2 / X = (K / X) * Y ^ 2 by ring]
  linarith only [mul_le_mul_of_nonneg_right (drain_small hs hx hK hη n) (sq_nonneg Y),
    mul_nonneg (mul_pos hp hη).le (sq_nonneg (r ^ (α + 2)))]

theorem row_nonneg (hs : 0 ≤ s) (hx : 0 < X) (hy : 1 ≤ Y)
    (he : X ≤ 2 * Y) (hK : 1 ≤ K) (hη : 0 < η) (n : ℕ) (r α : ℝ) :
    0 ≤ row n s α η K X Y r := by
  have hk : 1 / 100 ≤ K * Y ^ 2 / X := by
    rw [le_div_iff₀ hx]
    nlinarith only [he, hy, le_mul_of_one_le_left (sq_nonneg Y) hK]
  exact mul_nonneg (drain_pos hs hx n).le (sub_nonneg.mpr
    (le_add_of_nonneg_of_le (by positivity) hk))

theorem radial_charge (hr : 0 ≤ r) (hη : 0 < η)
    (hx : 0 < X) (hy : 1 ≤ Y) (hxy : Y ≤ X)
    (hsplit : 2 * bound n * r ^ (γ + 2) ≤ η * r ^ (α + 2) + K) :
    2 * bound n * r ^ (γ + 2) * Y ^ 2 / X ≤
      η * (Y ^ 2 + (r ^ (α + 2)) ^ 2) + K * Y ^ 2 / X := by
  have hu := Real.rpow_nonneg hr (α + 2)
  have hy' := zero_lt_one.trans_le hy
  have hm : Y ^ 2 / X ≤ Y := (div_le_iff₀ hx).mpr (by nlinarith)
  have he : r ^ (α + 2) * Y ≤ Y ^ 2 + (r ^ (α + 2)) ^ 2 := by
    nlinarith [sq_nonneg (Y - r ^ (α + 2))]
  have ht := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hm hu).trans he) hη.le
  rw [mul_div_assoc, mul_div_assoc K]
  linarith only [ht,mul_le_mul_of_nonneg_right hsplit (div_nonneg (sq_nonneg Y) hx.le)]

end Continuation.Uniform
end FengWangKac.Boltzmann
