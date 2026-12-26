import FengWangKac.RotationCalculus
import FengWangKac.RotationExpansion
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# The angular Laplacian on products and coordinates

Multiplication by a coordinate raises the homogeneous degree by one.
The mixed term in the angular product rule can be computed recursively
without extending a function off a sphere.
-/

noncomputable section
open scoped InnerProductSpace ContDiff Matrix
open Finset

namespace FengWangKac.Rotation

namespace Solid

def coord (j : Fin 3) (x : Velocity) := x j

def rad (x : Velocity) : ℝ := ‖x‖ ^ 2

def pair (f g : Velocity → ℝ) (x : Velocity) := ∑ i, X i f x * X i g x

theorem coord_smooth (j : Fin 3) : ContDiff ℝ ∞ (coord j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

theorem rad_smooth : ContDiff ℝ ∞ rad := contDiff_id.norm_sq ℝ

theorem X_coord (i j : Fin 3) (x : Velocity) : X i (coord j) x = rot i x j := by
  change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j)) x _ = _
  rw [ContinuousLinearMap.fderiv]
  rfl

theorem X_rad (i : Fin 3) (x : Velocity) : X i rad x = 0 := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) (x := x)).norm_sq
  change fderiv ℝ (fun x : Velocity => ‖id x‖ ^ 2) x _ = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply,id]
  have he : ⟪x,rot i x⟫_ℝ = ⟪axis i,cross x x⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    change ((axis i).ofLp ⨯₃ x.ofLp) ⬝ᵥ x.ofLp = (x.ofLp ⨯₃ x.ofLp) ⬝ᵥ (axis i).ofLp
    rw [dotProduct_comm, dotProduct_comm _ (axis i).ofLp]
    exact triple_product_permutation _ _ _
  simp [he]

variable {f g : Velocity → ℝ}

theorem X_plus (i : Fin 3) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    X i (fun x => f x + g x) = fun x => X i f x + X i g x := by
  ext x
  simp only [X,fderiv_fun_add (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), ContinuousLinearMap.add_apply]

theorem lap_plus (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Velocity) :
    lap (fun x => f x + g x) x = lap f x + lap g x := by
  unfold lap
  simp only [X_plus _ hf hg,X_plus _ (X_smooth _ hf) (X_smooth _ hg),sum_add_distrib]

theorem lap_product (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Velocity) :
    lap (fun y => f y * g y) x = lap f x * g x + f x * lap g x + 2 * pair f g x := by
  unfold lap pair
  rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show X i (fun y => f y * g y) = _ from funext (X_mul i hf hg)]
  rw [X_plus i ((X_smooth i hf).mul hg) (hf.mul (X_smooth i hg))]
  dsimp only
  rw [X_mul i (X_smooth i hf) hg,X_mul i hf (X_smooth i hg)]
  ring

theorem lap_coord (j : Fin 3) (x : Velocity) : lap (coord j) x = -2 * coord j x := by
  have he (i : Fin 3) : X i (X i (coord j)) x = rot i (rot i x) j := by
    rw [show X i (coord j) = _ from funext (X_coord i j)]
    let A := (EuclideanSpace.proj (𝕜 := ℝ) j).comp (cross (axis i)).toContinuousLinearMap
    exact DFunLike.congr_fun (A.hasFDerivAt (x := x)).fderiv (rot i x)
  unfold lap
  simp_rw [he]
  have hh (i : Fin 3) : rot i (rot i x) = x i • axis i - x := by
    have h₁ : (axis i).ofLp ⬝ᵥ x.ofLp = x i := by
      simp [axis,dotProduct]
    have h₂ : (axis i).ofLp ⬝ᵥ (axis i).ofLp = 1 := by
      simp [axis,dotProduct]
    apply WithLp.ofLp_injective
    change (axis i).ofLp ⨯₃ ((axis i).ofLp ⨯₃ x.ofLp) = x i • (axis i).ofLp - x.ofLp
    rw [cross_cross_eq_smul_sub_smul',h₁,h₂,one_smul]
  simp_rw [hh]
  simp [axis,coord,EuclideanSpace.single_apply,Finset.sum_sub_distrib]
  ring

theorem pair_coord (i j : Fin 3) (x : Velocity) :
    pair (coord i) (coord j) x = (if i = j then rad x else 0) - coord i x * coord j x := by
  have he (k j : Fin 3) : X k (coord j) x = (cross x (axis j)) k := by
    have ha : ⟪axis j,rot k x⟫_ℝ = ⟪axis k,cross x (axis j)⟫_ℝ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
      change ((axis k).ofLp ⨯₃ x.ofLp) ⬝ᵥ (axis j).ofLp =
        (x.ofLp ⨯₃ (axis j).ofLp) ⬝ᵥ (axis k).ofLp
      rw [dotProduct_comm, dotProduct_comm _ (axis k).ofLp]
      exact triple_product_permutation _ _ _
    rw [X_coord]
    simpa only [axis,EuclideanSpace.inner_single_left,map_one,one_mul] using ha
  have hp : pair (coord i) (coord j) x = ⟪cross x (axis j),cross x (axis i)⟫_ℝ := by
    simp only [pair,he,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct]
    rfl
  rw [hp,cross_inner,real_inner_self_eq_norm_sq]
  simp [axis,coord,rad,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
    EuclideanSpace.single_apply,mul_comm]

end Solid
end FengWangKac.Rotation
