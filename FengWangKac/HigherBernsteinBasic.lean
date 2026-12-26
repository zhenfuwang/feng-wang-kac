import FengWangKac.HigherTime
import FengWangKac.HigherContraction

/-!
# Ordered coordinate derivatives of arbitrary order

The finite tuple description indexes the tensor norm. Lists provide
the same derivatives in a form convenient for the product rule, since
distributing derivatives among factors changes the lengths of the lists.
-/

noncomputable section
open scoped ContDiff

namespace FengWangKac

open Higher Bernstein

variable {m : ℕ} {f : Velocity → ℝ}

namespace HigherBernstein

abbrev Word := List (Fin 3)

def partialD (I : Word) := orderedDerivative (I.map basis)

@[simp] theorem nil (f : Velocity → ℝ) : partialD [] f = f := rfl

@[simp] theorem cons (i : Fin 3) (I : Word) (f : Velocity → ℝ) :
    partialD (i :: I) f = D (basis i) (partialD I f) := rfl

theorem smooth (hf : ContDiff ℝ ∞ f) (I : Word) : ContDiff ℝ ∞ (partialD I f) := by
  induction I with
  | nil => exact hf
  | cons i I ih => exact smooth_D ih _

end HigherBernstein

/-- Ordered derivatives, retaining repeated and permuted directions. -/
def orderedD (I : Fin m → Fin 3) := HigherBernstein.partialD (List.ofFn I)

theorem orderedD_zero (I : Fin 0 → Fin 3) (f : Velocity → ℝ) :
    orderedD I f = f := by simp [orderedD]

theorem orderedD_cons (i : Fin 3) (I : Fin m → Fin 3) (f : Velocity → ℝ) :
    orderedD (Fin.cons i I) f = D (basis i) (orderedD I f) := by
  simp [orderedD,List.ofFn_succ]

theorem orderedD_smooth (hf : ContDiff ℝ ∞ f) (I : Fin m → Fin 3) :
    ContDiff ℝ ∞ (orderedD I f) := HigherBernstein.smooth hf _

theorem orderedD_get (I : HigherBernstein.Word) (f : Velocity → ℝ) :
    orderedD I.get f = HigherBernstein.partialD I f := by simp [orderedD]

/-- The squared Euclidean norm of the full tensor of order m. -/
def orderedSquare (m : ℕ) (f : Velocity → ℝ) (v : Velocity) :=
  ∑ I : Fin m → Fin 3, orderedD I f v ^ 2

def orderedDissipation (m : ℕ) (S : DiffusionFrame) (f : Velocity → ℝ) (v : Velocity) :=
  ∑ I : Fin m → Fin 3, frameQuadratic S (higherTheta f (orderedD I f) v)

end FengWangKac
