import FengWangKac.SharpSmoothProducts

/-!
# Estimates before division by the mollified density

The three spatial coordinates and the nine contraction terms are
counted explicitly. The bounds for the vector and scalar errors
retain their respective powers of the smoothing radius.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Sharp
open Higher Bernstein

variable {f : Velocity → ℝ} {l L G H h : ℝ}

theorem triple_bound {x y : Fin 3 → ℝ} {C : ℝ} (h : ∀ i, |x i - y i| ≤ C) :
    |(∑ i, x i) - ∑ i, y i| ≤ 3 * C := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem vector_bound {v : Velocity} {C : ℝ} (h : ∀ i, |⟪basis i,v⟫_ℝ| ≤ C) : ‖v‖ ≤ 3 * C := by
  have hv : ∑ i, ⟪basis i,v⟫_ℝ • basis i = v := by
    simpa only [basis, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' v
  rw [← hv]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,norm_basis,mul_one]
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem combine_bound {x y z w A B c : ℝ} (hc : 0 ≤ c) (h₁ : |x-y| ≤ A) (h₂ : |z-w| ≤ B) :
    |(x+c*z)-(y+c*w)| ≤ A+c*B := by
  rw [show (x+c*z)-(y+c*w) = (x-y) + c * (z-w) by ring]
  refine (abs_add_le _ _).trans (add_le_add h₁ ?_)
  rw [abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h₂ hc

namespace Slice

theorem error_component (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1)
    (v : Velocity) (i : Fin 3) :
    |⟪basis i,smooth h (landauMassFlux f) v - landauMassFlux (smooth h f) v⟫_ℝ| ≤
      10 * coeffScale l L G * localError f G H h v * h^2 := by
  let X := fun j w => D (basis j) f w * matrix f i j w
  let Y := fun w => f w * drift f i w
  have hc (j) : Continuous (X j) := (d.direction j).continuous.mul (d.matrix_cont i j)
  have hy : Continuous Y := d.diff.continuous.mul (d.drift_cont i)
  have he : (fun w => ⟪basis i,landauMassFlux f w⟫_ℝ) =
      fun w => (∑ j, X j w) + 2 * Y w := funext (d.flux_coord i)
  have hs := smooth_combine (continuous_finset_sum univ (fun j _ => hc j)) hy 2 h v
  rw [inner_sub_right,smooth_inner d.massFlux.continuous,he,
    (d.averaged hh hh').flux_coord,hs,smooth_sum hc]
  refine (combine_bound zero_le_two (triple_bound (d.gradient_product hh hh' v i))
    (d.drift_product hh hh' v i)).trans_eq ?_
  ring

theorem vector_error (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    ‖smooth h (landauMassFlux f) v - landauMassFlux (smooth h f) v‖ ≤
      30 * coeffScale l L G * localError f G H h v * h^2 :=
  (vector_bound (d.error_component hh hh' v)).trans_eq (by ring)

theorem scalar_numerator (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    |smooth h (velocityDivergence (landauMassFlux f)) v -
      velocityDivergence (landauMassFlux (smooth h f)) v| ≤
      (18 * coeffScale l L G + 16 * π * L) * localError f G H h v * h := by
  let X := fun i j w => matrix f i j w * secondPartial f i j w
  let Y := fun w => f w ^ 2
  have hc (i j) : Continuous (X i j) := (d.matrix_cont i j).mul (d.second_cont i j)
  have hx (i) : Continuous (fun w => ∑ j, X i j w) :=
    continuous_finset_sum univ (fun j _ => hc i j)
  have hy : Continuous Y := d.diff.continuous.pow 2
  have he : velocityDivergence (landauMassFlux f) =
      fun w => (∑ i, ∑ j, X i j w) + 8 * π * Y w := funext d.rate_coord
  have hs := smooth_combine (continuous_finset_sum univ (fun i _ => hx i)) hy (8 * π) h v
  rw [he,(d.averaged hh hh').rate_coord,hs,smooth_sum hx]
  have he' (i) : smooth h (fun w => ∑ j, X i j w) v = ∑ j, smooth h (X i j) v :=
    smooth_sum (hc i) h v
  simp_rw [he']
  refine (combine_bound (by positivity : 0 ≤ 8 * π)
    (triple_bound (fun i => triple_bound (d.hessian_product hh hh' v i)))
    (d.density_product hh hh' v)).trans_eq ?_
  ring

end Slice
end FengWangKac.Sharp
