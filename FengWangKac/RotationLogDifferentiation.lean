import FengWangKac.RotationCalculus
import FengWangKac.RotationLogAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Angular derivatives of the logarithmic square

Multiplying the first derivative by the square root removes the
denominator. Differentiating this identity keeps the correct order of
the two rotation fields without using a commutation relation.
-/

noncomputable section
open Real
open scoped ContDiff

namespace FengWangKac.Rotation.LogComparison

variable {g : Velocity → ℝ}

def logSquare (g : Velocity → ℝ) (x : Velocity) := log (g x ^ 2)

def correction (g : Velocity → ℝ) (i j : Fin 3) (x : Velocity) :=
  (X i g x * X j g x) * X j (logSquare g) x

theorem smooth (hg : ContDiff ℝ ∞ g) (hp : ∀ x, 0 < g x) :
    ContDiff ℝ ∞ (logSquare g) :=
  (hg.pow 2).log fun x => pow_ne_zero _ (hp x).ne'

theorem correction_smooth (hg : ContDiff ℝ ∞ g) (hp : ∀ x, 0 < g x) (i j : Fin 3) :
    ContDiff ℝ ∞ (correction g i j) :=
  ((X_smooth i hg).mul (X_smooth j hg)).mul (X_smooth j (smooth hg hp))

theorem first (hg : ContDiff ℝ ∞ g) (hp : ∀ x, 0 < g x) (j : Fin 3) (x : Velocity) :
    g x * X j (logSquare g) x = 2 * X j g x := by
  have h := ((hg.mul hg).differentiable (by simp) x)
  change DifferentiableAt ℝ (fun y => g y * g y) x at h
  have hx := hp x
  unfold logSquare
  simp only [sq,X]
  rw [fderiv.log h (by positivity),ContinuousLinearMap.smul_apply,smul_eq_mul]
  have h₁ := X_mul j hg hg x
  unfold X at h₁
  rw [h₁]
  field_simp
  ring

theorem second (hg : ContDiff ℝ ∞ g) (hp : ∀ x, 0 < g x) (i j : Fin 3) (x : Velocity) :
    g x * X i (X j (logSquare g)) x =
      2 * X i (X j g) x - X i g x * X j (logSquare g) x := by
  have he : (fun y => g y * X j (logSquare g) y) = fun y => 2 * X j g y :=
    funext (first hg hp j)
  have h := X_mul i hg (X_smooth j (smooth hg hp)) x
  rw [he] at h
  have h₂ : X i (fun y => 2 * X j g y) x = 2 * X i (X j g) x := by
    rw [X,fderiv_const_mul ((X_smooth j hg).differentiable (by simp) x)]
    rfl
  rw [h₂] at h
  exact eq_sub_of_add_eq' h.symm

theorem pointwise (hg : ContDiff ℝ ∞ g) (hp : ∀ x, 0 < g x) (x : Velocity) :
    8 * (∑ i, ∑ j, X i (X j g) x ^ 2) ≤
      5 * (∑ i, ∑ j, g x ^ 2 * X i (X j (logSquare g)) x ^ 2) +
        4 * (∑ i, ∑ j, X i (correction g i j) x) := by
  simp only [← mul_pow]
  refine compare (fun i j => g x * X i (X j (logSquare g)) x)
    (fun i j => X i (X j g) x) (fun i j => X i (correction g i j) x) ?_
  intro i j
  dsimp only
  unfold correction
  rw [X_mul i ((X_smooth i hg).mul (X_smooth j hg)) (X_smooth j (smooth hg hp)),
    X_mul i (X_smooth i hg) (X_smooth j hg)]
  exact cell (first hg hp j x) (second hg hp i j x) (second hg hp j j x)

end FengWangKac.Rotation.LogComparison
