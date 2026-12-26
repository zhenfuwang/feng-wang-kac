import FengWangKac.WeakMassTrace
import FengWangKac.LandauFluxEquivalenceFrame
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Product rule for weak testing of the nondivergence equation

For the tensor A[f], integrate the divergence of u A[f] ∇g. Compact
support of either u or g suffices, so the two roles can subsequently be
interchanged even when one argument is the density. Only one derivative
of the convolved matrix is taken here.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac.WeakMass
open Bernstein

variable {f u g : Velocity → ℝ} {K a : ℝ}

/-- The first-order mixed term in the product rule. -/
def mixed (f u g : Velocity → ℝ) (v : Velocity) :=
  ∑ i, ∑ j, D (axis i) u v * D (axis j) g v * landauBilinear f v (axis i) (axis j)

/-- Divergence of a test times the diffusion applied to a gradient. -/
def divergence (f u g : Velocity → ℝ) (v : Velocity) :=
  ∑ i, ∑ j, D (axis i)
    (fun x => u x * D (axis j) g x * landauBilinear f x (axis i) (axis j)) v

theorem mixed_comm (f u g : Velocity → ℝ) (v : Velocity) : mixed f u g v = mixed f g u v := by
  unfold mixed
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (D _ u v)]
  simp only [landauBilinear, coulomb_symmetric _ (axis j) (axis i),
    real_inner_comm (axis i) (coulomb _ (axis j))]

private theorem compact_derivative {u : Velocity → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (p : Velocity) :
    Integrable (D p u) ∧ (∫ v, D p u v) = 0 := by
  have hi : Integrable (D p u) :=
    ((hu.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ p)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := u) (v := p)
    (by simp) (by simpa using hi) (by simpa using hu.continuous.integrable_of_hasCompactSupport hc)
    (differentiable_const _) (hu.differentiable le_rfl)
  refine ⟨hi,?_⟩
  unfold D
  simpa using h

theorem divergence_integral (hw : FluxWeight f K a) (hu : ContDiff ℝ ∞ u)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport u ∨ HasCompactSupport g) :
    Integrable (divergence f u g) ∧ (∫ v, divergence f u g v) = 0 := by
  let F (i j : Fin 3) (v : Velocity) :=
    u v * D (axis j) g v * landauBilinear f v (axis i) (axis j)
  have he (i j) : Integrable (D (axis i) (F i j)) ∧ (∫ v, D (axis i) (F i j) v) = 0 := by
    have h₁ : ContDiff ℝ 1 (F i j) :=
      ((hu.mul (smooth_D hg _)).of_le (by simp)).mul (hw.bilinear_contDiff _ _)
    have h₂ : HasCompactSupport (F i j) := by
      have h' : HasCompactSupport (u * D (axis j) g) := by
        rcases hc with hc | hc
        · exact hc.mul_right
        · exact (hc.fderiv_apply ℝ _).mul_left
      exact h'.mul_right
    exact compact_derivative h₁ h₂ _
  have hi (i) (_ : i ∈ univ) : Integrable (fun v => ∑ j, D (axis i) (F i j) v) :=
    integrable_finset_sum _ fun j _ => (he i j).1
  refine ⟨integrable_finset_sum _ hi,?_⟩
  change (∫ v, ∑ i, ∑ j, D (axis i) (F i j) v) = 0
  rw [integral_finset_sum _ hi]
  refine sum_eq_zero fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => (he i j).1]
  exact sum_eq_zero fun j _ => (he i j).2

private theorem D_product (hu : Differentiable ℝ u) (hg : Differentiable ℝ g) (p v : Velocity) :
    D p (fun x => u x * g x) v = D p u v * g v + u v * D p g v := by
  simp only [D, fderiv_fun_mul (hu v) (hg v), ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, smul_eq_mul]
  ring

theorem drift_product (hu : Differentiable ℝ u) (hg : Differentiable ℝ g) (f : Velocity → ℝ)
    (v : Velocity) :
    drift f (fun x => u x * g x) v = g v * drift f u v + u v * drift f g v := by
  simp only [drift, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he := D_product hu hg (axis i) v
  unfold D at he
  rw [he]
  ring

private theorem product_entry (hw : FluxWeight f K a) (hu : ContDiff ℝ ∞ u)
    (hg : ContDiff ℝ ∞ g) (v : Velocity) (i j : Fin 3) :
    D (axis i) (fun x => u x * D (axis j) g x * landauBilinear f x (axis i) (axis j)) v =
      D (axis i) u v * D (axis j) g v * landauBilinear f v (axis i) (axis j) +
      u v * (D (axis i) (D (axis j) g) v * landauBilinear f v (axis i) (axis j)) +
      u v * D (axis j) g v * D (axis i) (fun x => landauBilinear f x (axis i) (axis j)) v := by
  have h₁ := hu.differentiable (by simp)
  have h₂ := (smooth_D hg (axis j)).differentiable (by simp)
  rw [D_product (h₁.fun_mul h₂) ((hw.bilinear_contDiff _ _).differentiable le_rfl),
    D_product h₁ h₂]
  ring

private theorem first_order (hw : FluxWeight f K a) (u g : Velocity → ℝ) (v : Velocity) :
    (∑ i, ∑ j, u v * D (axis j) g v *
      D (axis i) (fun x => landauBilinear f x (axis i) (axis j)) v) =
      -2 * u v * drift f g v := by
  rw [sum_comm, drift, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  have he : (∑ i, D (axis i) (fun x => landauBilinear f x (axis i) (axis j)) v) =
      -2 * coulombMoment f v (axis j) := hw.trace_landauBilinear v _
  rw [he, D]
  ring

/-- Expansion against an arbitrary test, even when the frame is not continuous. -/
theorem laplacian (hw : FluxWeight f K a) (hg : ContDiff ℝ ∞ g)
    (v : Velocity) (S : DiffusionFrame)
    (hS : ∀ p, frameQuadratic S p = landauQuadratic f v p) :
    frameLaplacian S g v =
      ∑ i, ∑ j, D (axis i) (D (axis j) g) v * landauBilinear f v (axis i) (axis j) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (i : Fin 3) : e i = axis i := EuclideanSpace.basisFun_apply _ _ _
  rw [laplacian_hessian hg, frame_hessian_expand e]
  refine sum_congr rfl fun i _ => ?_
  rw [frame_expand e]
  refine sum_congr rfl fun j _ => ?_
  have hd : ⟪fderiv ℝ (gradient g) v (e i),e j⟫_ℝ = D (e i) (D (e j) g) v := by
    simpa only [gradient_inner] using
      (D_inner_const ((smooth_gradient hg).differentiable (by simp) v) (e i) (e j)).symm
  rw [hd, frameBilinear_comm, hw.frameBilinear_eq v S hS, he, he]

theorem divergence_eq (hw : FluxWeight f K a) (hu : ContDiff ℝ ∞ u)
    (hg : ContDiff ℝ ∞ g) (v : Velocity) (S : DiffusionFrame)
    (hS : ∀ p, frameQuadratic S p = landauQuadratic f v p) :
    divergence f u g v =
      mixed f u g v + u v * frameLaplacian S g v + -2 * u v * drift f g v := by
  rw [divergence, mixed, laplacian hw hg v S hS, ← first_order hw u g v]
  simp only [product_entry hw hu hg, sum_add_distrib, mul_sum]

end FengWangKac.WeakMass
