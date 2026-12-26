import FengWangKac.RotationBasic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integration by parts for rotations

Each coordinate of the rotation field has zero derivative in its own
direction. A radial compact weight has zero angular derivatives and
hence preserves the skew-adjoint identity.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace Matrix

namespace FengWangKac.Rotation

variable {ρ g f : Velocity → ℝ}

theorem rot_smooth (i : Fin 3) : ContDiff ℝ ∞ (rot i) :=
  (cross (axis i)).toContinuousLinearMap.contDiff

theorem X_smooth (i : Fin 3) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (X i g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply (rot_smooth i)

theorem X_mul (i : Fin 3) (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (x : Velocity) :
    X i (fun y => g y * f y) x = X i g x * f x + g x * X i f x := by
  rw [X,fderiv_fun_mul (hg.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,X]
  ring

private theorem zero_coord (i j : Fin 3) : rot i (axis j) j = 0 := by
  have hz : ⟪axis j,rot i (axis j)⟫_ℝ =
      ⟪cross (axis j) (axis j),axis i⟫_ℝ := by
    rw [real_inner_comm _ (axis j)]
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    change (axis j).ofLp ⬝ᵥ ((axis i).ofLp ⨯₃ (axis j).ofLp) =
      (axis i).ofLp ⬝ᵥ ((axis j).ofLp ⨯₃ (axis j).ofLp)
    exact triple_product_permutation _ _ _
  rw [cross_self_eq_zero,inner_zero_left] at hz
  simpa only [axis,EuclideanSpace.inner_single_left,map_one,one_mul] using hz

private theorem coordinate_integral (i j : Fin 3) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) :
    Integrable (fun x => rot i x j * fderiv ℝ g x (axis j)) ∧
      (∫ x, rot i x j * fderiv ℝ g x (axis j)) = 0 := by
  let R := (EuclideanSpace.proj (𝕜 := ℝ) j).comp (cross (axis i)).toContinuousLinearMap
  have hR (x : Velocity) : fderiv ℝ R x (axis j) = 0 := by
    rw [R.hasFDerivAt.fderiv]
    exact zero_coord i j
  have hx : Continuous (fun x => fderiv ℝ g x (axis j)) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (fun x => fderiv ℝ g x (axis j)) :=
    (hk.fderiv ℝ).comp_left (g := fun L : Velocity →L[ℝ] ℝ => L (axis j)) rfl
  have hi : Integrable (fun x => R x * fderiv ℝ g x (axis j)) :=
    (R.continuous.mul hx).integrable_of_hasCompactSupport hs.mul_left
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := R) (g := g)
    (v := axis j) (μ := volume) (by simp only [hR,zero_mul,integrable_zero]) hi
    ((R.continuous.mul hg.continuous).integrable_of_hasCompactSupport hk.mul_left)
    R.differentiable (hg.differentiable (by simp))
  simp only [hR,zero_mul,integral_zero,neg_zero] at he
  exact ⟨hi,he⟩

theorem integral_X (i : Fin 3) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    (∫ x, X i g x) = 0 := by
  have he (x : Velocity) : X i g x = ∑ j, rot i x j * fderiv ℝ g x (axis j) := by
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    have hz (j) : e j = axis j := EuclideanSpace.basisFun_apply _ _ _
    have h := congrArg (fderiv ℝ g x) (e.sum_repr' (rot i x))
    simp only [map_sum,map_smul,smul_eq_mul,hz,axis,EuclideanSpace.inner_single_left,
      map_one,one_mul] at h
    exact h.symm
  simp_rw [he]
  rw [integral_finset_sum _ (fun j _ => (coordinate_integral i j hg hk).1)]
  exact Finset.sum_eq_zero fun j _ => (coordinate_integral i j hg hk).2

theorem Weight.avg_X (h : Weight ρ) (i : Fin 3) (hg : ContDiff ℝ ∞ g) :
    avg ρ (X i g) = 0 := by
  have he := integral_X i (h.smooth.mul hg) h.compact.mul_right
  simpa only [avg,X_mul i h.smooth hg,h.tangent,zero_mul,zero_add] using he

theorem Weight.ibp (h : Weight ρ) (i : Fin 3) (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) :
    avg ρ (fun x => X i g x * f x) = -avg ρ (fun x => g x * X i f x) := by
  have hi : Integrable (fun x => ρ x * (X i g x * f x)) :=
    (h.smooth.continuous.mul ((X_smooth i hg).continuous.mul hf.continuous)).integrable_of_hasCompactSupport
      h.compact.mul_right
  have hj : Integrable (fun x => ρ x * (g x * X i f x)) :=
    (h.smooth.continuous.mul (hg.continuous.mul (X_smooth i hf).continuous)).integrable_of_hasCompactSupport
      h.compact.mul_right
  have he := h.avg_X i (hg.mul hf)
  simp only [avg,X_mul i hg hf,mul_add] at he
  rw [integral_add hi hj] at he
  exact eq_neg_of_add_eq_zero_left he

end FengWangKac.Rotation
