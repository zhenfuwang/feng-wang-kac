import FengWangKac.HigherSecond

/-!
# The Hessian and its weighted dissipation

The two sums below run over ordered pairs. In particular the mixed
partials each enter twice. The scalar estimates use the full dissipation
to handle each third derivative, with no loss of velocity weight.
-/

noncomputable section
open Real Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac
open Bernstein Higher

/-- Ordered second spatial derivative in the coordinate directions. -/
def secondPartial (f : Velocity → ℝ) (i j : Fin 3) := D (basis i) (D (basis j) f)

/-- The sum of squares of the nine ordered second derivatives. -/
def hessianSquare (f : Velocity → ℝ) (v : Velocity) :=
  ∑ i, ∑ j, secondPartial f i j v ^ 2

/-- Dissipation of the nine second derivatives in Lemma 2.8. -/
def secondDissipation (S : DiffusionFrame) (f : Velocity → ℝ) (v : Velocity) :=
  ∑ i, ∑ j, frameQuadratic S (higherTheta f (secondPartial f i j) v)

namespace Higher
variable {f : Velocity → ℝ} {S : DiffusionFrame} {v : Velocity} {c G : ℝ}

theorem norm_basis (i : Fin 3) : ‖basis i‖ = 1 := by simp [basis]

private theorem entry_le_sum (X : Fin 3 → Fin 3 → ℝ)
    (hx : ∀ i j, 0 ≤ X i j) (i j : Fin 3) : X i j ≤ ∑ k, ∑ l, X k l :=
  (single_le_sum (f := X i) (fun k _ => hx i k) (mem_univ j)).trans
    (single_le_sum (f := fun k => ∑ l, X k l) (fun k _ => sum_nonneg fun l _ => hx k l)
      (mem_univ i))

theorem hessian_nonneg (f : Velocity → ℝ) (v : Velocity) : 0 ≤ hessianSquare f v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem second_le (f : Velocity → ℝ) (v : Velocity) (i j : Fin 3) :
    |secondPartial f i j v| ≤ √(hessianSquare f v) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (entry_le_sum (fun k l => secondPartial f k l v ^ 2)
    (fun _ _ => sq_nonneg _) i j)

theorem secondDissipation_nonneg (S : DiffusionFrame) (f : Velocity → ℝ) (v : Velocity) :
    0 ≤ secondDissipation S f v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem theta_le (hc : 0 < c) (he : ∀ p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ frameQuadratic S p)
    (f : Velocity → ℝ) (i j : Fin 3) :
    ‖higherTheta f (secondPartial f i j) v‖ ≤
      √(secondDissipation S f v / (c / bracket v ^ 3)) := by
  have hv := bracket_pos v
  have h := entry_le_sum (fun k l => frameQuadratic S (higherTheta f (secondPartial f k l) v))
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) i j
  rw [← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (he _).trans h

theorem first_le (f : Velocity → ℝ) (v : Velocity) (i : Fin 3) :
    |D (basis i) f v| ≤ ‖gradient f v‖ := by
  rw [← gradient_inner]
  simpa only [norm_basis, mul_one] using abs_real_inner_le_norm (gradient f v) (basis i)

theorem third_le (hc : 0 < c) (he : ∀ p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ frameQuadratic S p)
    (hg : ‖logGradient f v‖ ≤ G * bracket v) (i j k : Fin 3) :
    |D (basis i) (D (basis j) (D (basis k) f)) v| ≤
      √(secondDissipation S f v / (c / bracket v ^ 3)) + √(hessianSquare f v) * (G * bracket v) := by
  refine (first_le (secondPartial f j k) v i).trans ?_
  have hh : gradient (secondPartial f j k) v =
      higherTheta f (secondPartial f j k) v + secondPartial f j k v • logGradient f v :=
    (sub_add_cancel _ _).symm
  rw [hh]
  apply (norm_add_le _ _).trans
  refine add_le_add (theta_le hc he f j k) ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (second_le f v j k) hg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem frozen_bound {A : Entries} {a b : ℝ}
    (ha : ∀ i j, |A i j v| ≤ a) (hb : ∀ i j, |D (basis i) (D (basis j) f) v| ≤ b) :
    |frozen A f v v| ≤ 9 * (a * b) := by
  have ha' := (abs_nonneg _).trans (ha 0 0)
  unfold frozen
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, a * b := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (ha i j) (hb i j) (abs_nonneg _) ha'
    _ = _ := by simp; ring

end Higher
end FengWangKac
