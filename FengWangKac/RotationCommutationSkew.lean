import FengWangKac.RotationVariation

/-!
# Skew cancellation for velocity rotations

The matrix of each infinitesimal rotation is skew. Its contraction with
either the Hessian of a scalar or the square of its gradient vanishes.
-/

noncomputable section
open Finset
open scoped ContDiff InnerProductSpace Matrix

namespace FengWangKac.Rotation.Commutation
open Bernstein

theorem perpendicular (i : Fin 3) (x : Velocity) : ⟪x,rot i x⟫_ℝ = 0 := by
  have he : ⟪x,rot i x⟫_ℝ = ⟪axis i,cross x x⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    change ((axis i).ofLp ⨯₃ x.ofLp) ⬝ᵥ x.ofLp = (x.ofLp ⨯₃ x.ofLp) ⬝ᵥ (axis i).ofLp
    rw [dotProduct_comm,dotProduct_comm _ (axis i).ofLp]
    exact triple_product_permutation _ _ _
  rw [he,cross_self_eq_zero,inner_zero_right]

theorem skew (i j k : Fin 3) : rot i (axis j) k = -rot i (axis k) j := by
  have he := perpendicular i (axis k + axis j)
  rw [show rot i (axis k + axis j) = rot i (axis k) + rot i (axis j)
    from map_add (cross (axis i)) _ _,inner_add_left,inner_add_right,inner_add_right,
    perpendicular,perpendicular,zero_add,add_zero] at he
  simpa only [axis,EuclideanSpace.inner_single_left,map_one,one_mul] using
    eq_neg_of_add_eq_zero_left he

theorem cancel (i : Fin 3) (A : Fin 3 → Fin 3 → ℝ) (ha : ∀ j k, A j k = A k j) :
    (∑ j, ∑ k, rot i (axis j) k * A j k) = 0 := by
  let x := ∑ j, ∑ k, rot i (axis j) k * A j k
  have he : x = -x := by
    unfold x
    rw [← sum_neg_distrib,sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [skew i k j,ha k j,neg_mul]
  change x = 0
  linarith only [he]

theorem D_expand (h : Velocity → ℝ) (v p : Velocity) :
    D p h v = ∑ k, p k * D (axis k) h v := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hz (j) : e j = axis j := EuclideanSpace.basisFun_apply _ _ _
  have he := congrArg (fderiv ℝ h v) (e.sum_repr' p)
  simp only [map_sum,map_smul,smul_eq_mul,hz,axis,EuclideanSpace.inner_single_left,
    map_one,one_mul] at he
  exact he.symm

theorem hessian_cancel {h : Velocity → ℝ} (hh : ContDiff ℝ ∞ h) (i : Fin 3) (v : Velocity) :
    (∑ j, D (rot i (axis j)) (D (axis j) h) v) = 0 := by
  refine Eq.trans ?_ (cancel i (fun j k => D (axis k) (D (axis j) h) v)
    (fun _ _ => D_comm hh.contDiffAt _ _))
  exact sum_congr rfl fun j _ => D_expand _ _ _

theorem square_cancel (h : Velocity → ℝ) (i : Fin 3) (v : Velocity) :
    (∑ j, D (axis j) h v * D (rot i (axis j)) h v) = 0 := by
  refine Eq.trans ?_ (cancel i (fun j k => D (axis j) h v * D (axis k) h v)
    (fun _ _ => mul_comm _ _))
  refine sum_congr rfl fun j _ => ?_
  rw [D_expand h v (rot i (axis j)),mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end FengWangKac.Rotation.Commutation
