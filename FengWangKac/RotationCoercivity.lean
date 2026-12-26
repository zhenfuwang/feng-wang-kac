import FengWangKac.RotationSpectral
import FengWangKac.RotationLog
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Angular coercivity for positive even functions

The gap six applies to the square root of the density. The logarithmic
Hessian comparison contributes the factor 8/5 and the first derivatives
convert with a factor four, giving the coercivity constant 12/5.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.Rotation

variable {ρ g F : Velocity → ℝ}

private theorem first_square (ρ : Velocity → ℝ) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ x, 0 < g x) (j : Fin 3) :
    avg ρ (fun x => g x ^ 2 * (X j (fun z => log (g z ^ 2)) x) ^ 2) =
      4 * avg ρ (fun x => (X j g x) ^ 2) := by
  have he (x : Velocity) : ρ x * (g x ^ 2 * (X j (LogComparison.logSquare g) x) ^ 2) =
      4 * (ρ x * (X j g x) ^ 2) := by
    rw [← mul_pow,LogComparison.first hg hp]
    ring
  unfold avg
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ he)

theorem Weight.square_coercivity_of_expansion (h : Weight ρ)
    (hp : ∀ p ∈ coordinateAlgebra, EvenExpansion p)
    (hg : ContDiff ℝ ∞ g) (hpos : ∀ x, 0 < g x) (he : ∀ x, g (-x) = g x) :
    12 / 5 * (∑ j, avg ρ (fun x => g x ^ 2 * (X j (fun z => log (g z ^ 2)) x) ^ 2)) ≤
      ∑ i, ∑ j, avg ρ (fun x =>
        g x ^ 2 * (X i (X j (fun z => log (g z ^ 2))) x) ^ 2) := by
  have hs := sum_le_sum (s := univ) fun j _ => h.even_gap_of_expansion hp hg he j
  rw [← mul_sum,sum_comm] at hs
  simp_rw [first_square ρ hg hpos]
  rw [← mul_sum]
  linarith only [hs,h.log_comparison hg hpos]

theorem Weight.log_coercivity_of_expansion (h : Weight ρ)
    (hp : ∀ p ∈ coordinateAlgebra, EvenExpansion p)
    (hF : ContDiff ℝ ∞ F) (hpos : ∀ x, 0 < F x) (he : ∀ x, F (-x) = F x) :
    12 / 5 * (∑ j, avg ρ (fun x => F x * (X j (fun z => log (F z)) x) ^ 2)) ≤
      ∑ i, ∑ j, avg ρ (fun x =>
        F x * (X i (X j (fun z => log (F z))) x) ^ 2) := by
  have hg := hF.sqrt (fun x => (hpos x).ne')
  have hg' : ∀ x, 0 < √(F x) := fun x => sqrt_pos.mpr (hpos x)
  have hg'' : ∀ x, √(F (-x)) = √(F x) := fun x => congrArg Real.sqrt (he x)
  simpa only [Real.sq_sqrt (hpos _).le] using h.square_coercivity_of_expansion hp hg hg' hg''

theorem coercivity_margin : (9:ℝ) / 4 < 12 / 5 := by norm_num

end FengWangKac.Rotation
