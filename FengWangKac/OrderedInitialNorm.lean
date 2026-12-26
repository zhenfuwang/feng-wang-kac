import FengWangKac.OrderedInitialData

/-! # Turning coordinate jet bounds into operator norm bounds -/

noncomputable section
open Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac.OrderedInitial
open Higher Bernstein HigherBernstein Ordered

variable {k : ℕ} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {f : Velocity → ℝ} {K c A t : ℝ}

theorem expansion (v : Velocity) : (∑ i, ⟪v,basis i⟫_ℝ • basis i) = v := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (i) : e i = basis i := EuclideanSpace.basisFun_apply _ _ _
  simpa only [he,real_inner_comm v] using e.sum_repr' v

theorem gradient_diff (h : ∀ i, Differentiable ℝ (D (basis i) f)) :
    Differentiable ℝ (gradient f) := by
  have he : gradient f = fun x => ∑ i, D (basis i) f x • basis i := by
    funext x
    simp only [← gradient_inner,expansion]
  rw [he]
  exact Differentiable.fun_sum fun i _ => (h i).smul (differentiable_const _)

theorem coordinate_bound {p : Velocity} (h : ∀ i, |⟪p,basis i⟫_ℝ| ≤ K) :
    ‖p‖ ≤ 3 * K := by
  calc
    _ = ‖∑ i, ⟪p,basis i⟫_ℝ • basis i‖ := by rw [expansion]
    _ ≤ ∑ _ : Fin 3, K := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      simpa only [norm_smul,norm_basis,mul_one,Real.norm_eq_abs] using h i
    _ = _ := by simp

theorem hessian_bound (hg : Differentiable ℝ (gradient f)) (v : Velocity)
    (h : ∀ i j, |D (basis i) (D (basis j) f) v| ≤ K) :
    ‖fderiv ℝ (gradient f) v‖ ≤ 9*K := by
  have hK := (abs_nonneg _).trans (h 0 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun p => ?_)
  rw [show 9*K*‖p‖ = 3*(3*K*‖p‖) by ring]
  refine coordinate_bound (fun j => ?_)
  change |⟪D p (gradient f) v,basis j⟫_ℝ| ≤ _
  rw [← D_inner_const (hg v)]
  simp only [gradient_inner]
  exact InitialCoupling.apply_le _ (fun i => h i j) _

theorem partial_bound {I : Word} {v : Velocity}
    (hh : ‖fderiv ℝ (gradient (partialD I f)) v‖ ≤ K)
    (hd : Differentiable ℝ (gradient (partialD I f))) (i j : Fin 3) :
    |partialD (i::j::I) f v| ≤ K := by
  have he : ⟪fderiv ℝ (gradient (partialD I f)) v (basis i),basis j⟫_ℝ =
      partialD (i::j::I) f v := by
    simpa only [gradient_inner] using (D_inner_const (hd v) (basis i) (basis j)).symm
  rw [← he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_basis,mul_one]
  exact ((fderiv ℝ (gradient (partialD I f)) v).le_opNorm _).trans
    (by simpa only [norm_basis,mul_one] using hh)

theorem initial_gradient (d : Data k u σ K c) (I : Index k) :
    Differentiable ℝ (gradient (component u I 0)) :=
  gradient_diff fun i => d.jets (i::List.ofFn I) (by simp)

theorem initial_hessian (d : Data k u σ K c) (hi : DensityBounds (k+2) A (u 0))
    (I : Index k) (v : Velocity) :
    ‖fderiv ℝ (gradient (component u I 0)) v‖ ≤ 9*A*bracket v ^ (k+2)*u 0 v := by
  have hh (i j) : |D (basis i) (D (basis j) (component u I 0)) v| ≤
      A*bracket v ^ (k+2)*u 0 v := by
    simpa only [List.length_cons,List.length_ofFn] using
      hi (i::j::List.ofFn I) (by simp) v
  exact (hessian_bound (initial_gradient d I) v hh).trans_eq (by ring)

end FengWangKac.OrderedInitial
