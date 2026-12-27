import FengWangKac.SharpLowerGaps

/-! # The one-label quadratic moment converges at order one over N -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}

def diagonalCost (A : Velocity →L[ℝ] Velocity) (l L D M : ℝ) (r : ℕ) :=
  √(2*D) * √((M+2) * blockCost A l L (r*2)^2)

theorem diagonal_le (A : Velocity →L[ℝ] Velocity) (i : Fin k) (V : Configuration k) :
    |diagonal A i V| ≤ |block A V| + |diagonal A i V| :=
  le_add_of_nonneg_left (abs_nonneg _)

theorem cross_le (A : Velocity →L[ℝ] Velocity) (i : Fin k) (V : Configuration k) :
    |cross A i V| ≤ |block A V| + |diagonal A i V| := abs_sub _ _

theorem Bounds.diagonal_upper (h : Bounds l L D p M F f) (hl : 0 < l) (hL : 0 < L)
    (hD : 0 ≤ D) (hp : 1 < p) (hr : 0 < r) (hr' : p⁻¹ + (r:ℝ)⁻¹ ≤ 1)
    (hc : Covariances A F d c) (hn : 0 < n) :
    |d - sigma A f| ≤ diagonalCost A l L D M r / n := by
  let i : Fin 1 := 0
  have hx := (continuous_diagonal A i).measurable
  have h₁ := block_moment hl hL (Nat.mul_pos hr (by decide : 0 < 2)) h.profile h.centered
    A i hx (diagonal_le A i)
  have h₂ : Ghost.Moment (Rosenthal.law (h.profile.toPositiveDensity.law : Measure Velocity) 1) r
      (fun V => diagonal A i V ^ 2) (blockCost A l L (r*2)^2) := by
    rw [sq (blockCost _ _ _ _)]
    exact (h₁.cauchy h₁).congr (ae_of_all _ fun V => by simp only [← sq,sq_abs])
  obtain ⟨hi,hb⟩ := h.marginal_power hp (show 1 ≤ n from hn)
  have he := h.rate.pair zero_lt_one hn
  obtain ⟨hj,hj'⟩ := sum_moment h.profile.toPositiveDensity he hp hr hr' hi hb h₂
  have ht := test_bound he hx.aemeasurable hj (h.rate.entropy zero_lt_one hn) hj'
  rw [h.diagonal_gap hl hL hc hn i,Nat.cast_one,← mul_assoc (2:ℝ),sqrt_mul (by positivity),
    sqrt_sq (by positivity : (0:ℝ) ≤ 1 / n)] at ht
  exact ht.trans_eq (by unfold diagonalCost; ring)

theorem many_gap {b s : ℝ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hd : d + ((n:ℝ)-1) * c = s) (he : 2*b ≤ |s - d|) :
    b * ((k:ℝ) / n) ≤ |((k:ℝ)-1)*c| := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hu : s - d = ((n:ℝ)-1)*c := by linarith
  rw [hu,abs_mul,abs_of_nonneg (by linarith : 0 ≤ (n:ℝ)-1)] at he
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ (k:ℝ)-1),← mul_div_assoc,
    div_le_iff₀ (by linarith : 0 < (n:ℝ))]
  have ht : 2*b ≤ (n:ℝ) * |c| := by linarith [abs_nonneg c]
  nlinarith only [mul_le_mul_of_nonneg_right ht (by linarith : (0:ℝ) ≤ k),
    mul_nonneg (sub_nonneg.mpr hk') (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg c))]

end FengWangKac.Sharp.Lower
