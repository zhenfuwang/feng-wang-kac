import FengWangKac.BernsteinMixed
import FengWangKac.BernsteinFrame
import FengWangKac.LandauBilinear

/-!
# Coordinate formulas for the diffusion term

The diffusion frame is frozen at the observation velocity. Twice
continuous differentiability in space suffices for the identity with
the Hessian contraction. No derivatives of a diffusion square root
are required.
-/

noncomputable section

open Real InnerProductSpace Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac
open Bernstein

variable {f : Velocity → ℝ} {K a : ℝ}

theorem differentiable_direction_of_twice (hf : ContDiff ℝ (1+1) f) (q : Velocity) :
    Differentiable ℝ (D q f) :=
  ((hf.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable le_rfl

private theorem gradient_direction (hf : ContDiff ℝ (1+1) f) (p q v : Velocity) :
    D p (D q f) v = ⟪fderiv ℝ (gradient f) v p, q⟫_ℝ := by
  have hg : Differentiable ℝ (gradient f) :=
    (toDual ℝ Velocity).symm.differentiable.comp
      ((hf.fderiv_right (m := 1) (by simp)).differentiable le_rfl)
  simpa only [gradient_inner] using D_inner_const (hg v) p q

theorem frameLaplacian_hessian_of_twice (hf : ContDiff ℝ (1+1) f)
    (σ : DiffusionFrame) (v : Velocity) :
    frameLaplacian σ f v = frameHessian σ (fderiv ℝ (gradient f) v) := by
  refine sum_congr rfl fun k _ => ?_
  let w := σ k
  let γ := fun r : ℝ => v + r • w
  have hd := hf.differentiable (by simp)
  have he : deriv (f ∘ γ) = D w f ∘ γ :=
    funext fun r => ((hd (γ r)).hasFDerivAt.comp_hasDerivAt r (velocity_line_deriv v w r)).deriv
  have hD := differentiable_direction_of_twice hf w (γ 0)
  change deriv (deriv (f ∘ γ)) 0 = _
  rw [he, (hD.hasFDerivAt.comp_hasDerivAt 0 (velocity_line_deriv v w 0)).deriv]
  change D w (D w f) (v + (0 : ℝ) • w) = _
  rw [zero_smul, add_zero, gradient_direction hf]

theorem FluxWeight.frameBilinear_eq (hw : FluxWeight f K a) (v : Velocity)
    (σ : DiffusionFrame) (hσ : ∀ q, frameQuadratic σ q = landauQuadratic f v q)
    (p q : Velocity) : frameBilinear σ p q = landauBilinear f v p q := by
  simp only [frame_polarize, hσ, hw.bilinear_polarization]

theorem FluxWeight.frameLaplacian_expansion (hw : FluxWeight f K a)
    (hf : ContDiff ℝ (1+1) f) (v : Velocity) (σ : DiffusionFrame)
    (hσ : ∀ q, frameQuadratic σ q = landauQuadratic f v q) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      D (EuclideanSpace.single i 1) (D (EuclideanSpace.single j 1) f) v *
        landauBilinear f v (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      frameLaplacian σ f v := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (i : Fin 3) : e i = EuclideanSpace.single i 1 := EuclideanSpace.basisFun_apply _ _ _
  rw [frameLaplacian_hessian_of_twice hf, frame_hessian_expand e]
  simp only [← he, gradient_direction hf]
  refine sum_congr rfl fun i _ => ?_
  rw [frame_expand e]
  refine sum_congr rfl fun j _ => ?_
  rw [frameBilinear_comm, hw.frameBilinear_eq v σ hσ]

/-- A divergence is the trace of the coordinate derivatives, even when
expressed using the gradient of each component. -/
theorem velocityDivergence_components (X : Velocity → Velocity) (v : Velocity) :
    velocityDivergence X v = ∑ i : Fin 3,
      D (EuclideanSpace.single i 1) (fun x => ⟪EuclideanSpace.single i 1,X x⟫_ℝ) v := by
  refine sum_congr rfl fun i _ => ?_
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [← gradient_inner, EuclideanSpace.inner_single_right]
  simp

end FengWangKac
