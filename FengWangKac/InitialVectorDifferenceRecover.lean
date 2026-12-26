import FengWangKac.InitialDifferenceRecover
import FengWangKac.InitialVectorDifferenceBasic

/-! # Recovering scalar second derivatives from the vector estimate -/

noncomputable section
open Real Finset
open scoped ContDiff

namespace FengWangKac.InitialVectorDifference
open InitialDifference

variable {ι : Type*} [Fintype ι] {g : ι → ℝ → Velocity → ℝ}
  {A B C t ρ : ℝ} {y p : Velocity}

private theorem scalar_bound {d r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hA : A ≤ C^2) (hd : d^2 ≤ r^4 * (A+B*r^2)) :
    |d| ≤ r^2 * (C + B/(2*C) * r^2) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * C * r^2 by positivity)
  rw [show 2 * C * r^2 * (r^2 * (C + B/(2*C) * r^2)) = 2*C^2*r^4 + B*r^6 by
    field_simp]
  have hs := sq_nonneg (|d| - r^2*C)
  rw [sub_sq,sq_abs] at hs
  linarith only [hd,hs,mul_le_mul_of_nonneg_left hA (pow_pos hr 4).le]

/-- Each component is bounded by the square root of the leading coefficient.
The higher-order penalty in the increment disappears in the Hessian. -/
theorem recover (hg : ∀ i, ContDiff ℝ ∞ (g i t)) (hρ : 0 < ρ) (hp : ‖p‖ = 1)
    (hC : 0 < C) (hA : A ≤ C^2)
    (hb : ∀ h : Velocity, ‖h‖ ≤ ρ → energy g t y h ≤ ‖h‖^4 * (A + B * ‖h‖^2)) (i : ι) :
    |directionalSecond (g i t) y p| ≤ C := by
  have he (e : ℝ) (hh : |e| = 1) : e * directionalSecond (g i t) y p ≤ C := by
    refine InitialDifference.recover (B := B/(2*C)) (hg i) hρ hp ?_
    intro h hle
    by_cases hz : h = 0
    · simp [hz,diff,two_mul]
    have h₁ : diff (g i t) y h ^ 2 ≤ energy g t y h :=
      single_le_sum (f := fun j => diff (g j t) y h ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    refine (le_abs_self _).trans ?_
    rw [abs_mul,hh,one_mul]
    exact scalar_bound hC (norm_pos_iff.mpr hz) hA (h₁.trans (hb h hle))
  refine abs_le.mpr ⟨?_,?_⟩
  · simpa using neg_le_neg (he (-1) (by norm_num))
  · simpa using he 1 abs_one

end FengWangKac.InitialVectorDifference
