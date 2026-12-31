import FengWangKac.BoltzmannHessianScalar
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Directional formulas for logarithmic curvature and frame overlaps -/

noncomputable section
open Real Set InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.Boltzmann.Fisher.Hessian

variable {p t a b : ℝ} {H K : Hess} {e u d : Axes} {q k l : coeff} {i j : Fin 3}

theorem basis_of_axes (he : Orthonormal ℝ e) :
    ∃ u : OrthonormalBasis (Fin 3) ℝ Velocity, ⇑u = e :=
  ⟨OrthonormalBasis.mk he (he.linearIndependent.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin,finrank_euclideanSpace_fin])).ge, by simp⟩

theorem overlap_sum (he : Orthonormal ℝ e) (x : Velocity) :
    ∑ i, ⟪e i,x⟫_ℝ^2 = ‖x‖^2 := by
  obtain ⟨u,rfl⟩ := basis_of_axes he
  simpa only [real_inner_comm x] using u.sum_sq_inner_left x

theorem overlap_one (he : Orthonormal ℝ e) (hu : Orthonormal ℝ u) (j : Fin 3) :
    ∑ i, ⟪e i,u j⟫_ℝ^2 = 1 := by rw [overlap_sum he,hu.norm_eq_one,one_pow]

/-- Diagonalization only uses the symmetric part. The original bilinear
form is allowed to be nonsymmetric. -/
structure Diagonal (H : Hess) (e : Axes) : Prop where
  ortho : Orthonormal ℝ e
  rep : ∀ x : Velocity, H x x = ∑ i, ⟪e i,x⟫_ℝ^2 * H (e i) (e i)

theorem diagonal_exists (H : Hess) : ∃ e, Diagonal H e := by
  let A := (toDual ℝ Velocity).symm.toContinuousLinearMap.comp ((2:ℝ)⁻¹ • (H + H.flip))
  have hr (x y : Velocity) : ⟪A x,y⟫_ℝ = (H x y + H y x)/2 := by
    change ⟪(toDual ℝ Velocity).symm (((2:ℝ)⁻¹ • (H + H.flip)) x), y⟫_ℝ = _
    simp only [
      toDual_symm_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.flip_apply,smul_eq_mul]
    ring
  have hs : A.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ
    rw [real_inner_comm (A y),hr,hr,add_comm]
  let u := hs.eigenvectorBasis finrank_euclideanSpace_fin
  let μ := hs.eigenvalues finrank_euclideanSpace_fin
  have hu (i) : A (u i) = μ i • u i := hs.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  have hd (x : Velocity) : H x x = ⟪A x,x⟫_ℝ := by rw [hr]; ring
  have hμ (i) : H (u i) (u i) = μ i := by
    rw [hd,hu,real_inner_smul_left,real_inner_self_eq_norm_sq,u.orthonormal.norm_eq_one]
    ring
  refine ⟨u,u.orthonormal,fun x => ?_⟩
  rw [hd,← u.sum_inner_mul_inner (A x) x]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have ht : ⟪A x,u i⟫_ℝ = ⟪A (u i),x⟫_ℝ := by rw [hr,hr,add_comm]
  rw [ht,hu,real_inner_smul_left,hμ]
  ring

end FengWangKac.Boltzmann.Fisher.Hessian
