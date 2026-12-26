import FengWangKac.RotationBasic
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # Finite spectral expansions of even polynomials -/

noncomputable section
open scoped ContDiff

namespace FengWangKac.Rotation

def EvenExpansion (p : Velocity → ℝ) : Prop :=
  ∃ (s : Finset ℝ) (q : ℝ → Velocity → ℝ),
    (∀ a ∈ s, (a = 0 ∨ 6 ≤ a) ∧ ContDiff ℝ ∞ (q a) ∧ ∀ x, lap (q a) x = -a * q a x) ∧
    ∀ x, (p x + p (-x)) / 2 = ∑ a ∈ s, q a x

def coordinateAlgebra := Algebra.adjoin ℝ (Set.range (fun i : Fin 3 => fun v : Velocity => v i))

end FengWangKac.Rotation
