import FengWangKac.BernsteinBasic

/-!
# Differentiating contractions with the diffusion matrix

The diffusion frame itself may be discontinuous. Polarization in a fixed
orthonormal basis reduces joint differentiability of all contractions
to differentiability of the quadratic form with fixed vector arguments.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace

namespace FengWangKac.Bernstein

variable {σ : Velocity → DiffusionFrame}

theorem frame_polarize (S : DiffusionFrame) (p q : Velocity) :
    frameBilinear S p q =
      (frameQuadratic S (p + q) - frameQuadratic S p - frameQuadratic S q) / 2 := by
  simp only [frameQuadratic, frameBilinear, ← sum_sub_distrib, sum_div, inner_add_left]
  exact sum_congr rfl fun _ _ => by ring

theorem frame_expand (e : OrthonormalBasis (Fin 3) ℝ Velocity)
    (S : DiffusionFrame) (p q : Velocity) :
    frameBilinear S p q = ∑ i, ⟪p,e i⟫_ℝ * frameBilinear S (e i) q := by
  unfold frameBilinear
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun k _ => ?_
  simp only [← mul_assoc, ← sum_mul, e.sum_inner_mul_inner]

theorem frame_hessian_expand (e : OrthonormalBasis (Fin 3) ℝ Velocity)
    (S : DiffusionFrame) (H : Velocity →L[ℝ] Velocity) :
    frameHessian S H = ∑ i, frameBilinear S (H (e i)) (e i) := by
  unfold frameHessian frameBilinear
  rw [sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun k _ => ?_
  nth_rw 1 [← e.sum_repr' (S k)]
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
  exact sum_congr rfl fun _ _ => mul_comm _ _

section

variable (hd : ∀ p, Differentiable ℝ (fun x => frameQuadratic (σ x) p))
include hd

theorem frame_fixed_diff (p q : Velocity) :
    Differentiable ℝ (fun x => frameBilinear (σ x) p q) := by
  simp_rw [frame_polarize, div_eq_mul_inv]
  exact (((hd (p + q)).sub (hd p)).sub (hd q)).mul_const ((2 : ℝ)⁻¹)

theorem frame_half_diff (p : Velocity × Velocity → Velocity) (hp : Differentiable ℝ p)
    (q : Velocity) :
    Differentiable ℝ (fun z : Velocity × Velocity => frameBilinear (σ z.1) (p z) q) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  simp_rw [frame_expand e _ (p _)]
  exact Differentiable.fun_sum fun i _ => (hp.inner ℝ (differentiable_const _)).mul
    ((frame_fixed_diff hd (e i) q).comp differentiable_fst)

theorem frame_quadratic_diff (p : Velocity → Velocity) (hp : Differentiable ℝ p) :
    Differentiable ℝ (fun z : Velocity × Velocity => frameQuadratic (σ z.1) (p z.2)) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (z : Velocity × Velocity) :
      frameQuadratic (σ z.1) (p z.2) =
        ∑ i, ⟪p z.2,e i⟫_ℝ * frameBilinear (σ z.1) (p z.2) (e i) := by
    rw [← frameBilinear_self, frame_expand e]
    exact sum_congr rfl fun _ _ => by rw [frameBilinear_comm]
  simp_rw [he]
  have h := hp.comp (differentiable_snd (E := Velocity))
  exact Differentiable.fun_sum fun i _ => (h.inner ℝ (differentiable_const _)).mul
    (frame_half_diff hd _ h _)

theorem frame_hessian_diff (H : Velocity → Velocity →L[ℝ] Velocity) (hH : Differentiable ℝ H) :
    Differentiable ℝ (fun z : Velocity × Velocity => frameHessian (σ z.1) (H z.2)) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  simp_rw [frame_hessian_expand e]
  exact Differentiable.fun_sum fun i _ =>
    frame_half_diff hd _ ((hH.comp differentiable_snd).clm_apply (differentiable_const _)) _

end
end FengWangKac.Bernstein
