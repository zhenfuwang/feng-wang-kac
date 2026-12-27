import FengWangKac.SharpDualScale

/-!
# Power matching at the short-distance cutoff
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {v w z p u : Velocity}

variable {N r : ℕ} {η q : ℝ}

def shortScale (N r : ℕ) := (N:ℝ)^(-(1+1/(2*(r:ℝ))))

theorem shortScale_pos (hN : 0 < N) (r : ℕ) : 0 < shortScale N r :=
  Real.rpow_pos_of_pos (by positivity) _

theorem shortScale_first (hN : 0 < N) (hr : 0 < r) :
    (N:ℝ)^(-(3/2):ℝ) ≤ shortScale N r := by
  apply rpow_le_rpow_of_exponent_le (show 1 ≤ (N:ℝ) by exact_mod_cast hN)
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ht : 1 / (2 * (r:ℝ)) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

theorem shortScale_last (hN : 0 < N) (hr : 0 < r) :
    (N:ℝ)^(r-1) * shortScale N r ^ r = (N:ℝ)^(-(3/2):ℝ) := by
  have hn : 0 < (N:ℝ) := by positivity
  rw [← rpow_natCast,shortScale,← rpow_natCast,← rpow_mul hn.le,← rpow_add hn]
  congr 1
  rw [Nat.cast_sub hr,Nat.cast_one]
  field_simp
  ring

theorem shortScale_gain (hN : 0 < N) (hr : 0 < r) (hq : 0 < q)
    (hrq : r ≤ 2*q) (hη : η < 1/(100*q)) :
    shortScale N r * ((N:ℝ)^((1:ℝ)/2+3*η))^2 ≤ 1 := by
  have hn : 0 < (N:ℝ) := by positivity
  rw [shortScale,← rpow_natCast,← rpow_mul hn.le,← rpow_add hn,Nat.cast_ofNat]
  refine rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) ?_
  have ht : (6:ℝ)/(100*q) ≤ 1/(2*r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [show (6:ℝ)/(100*q) = 6*(1/(100*q)) by ring] at ht
  linarith

end FengWangKac.Sharp.DualFlux
