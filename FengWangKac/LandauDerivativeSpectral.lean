import FengWangKac.LandauDerivativeBernstein
import FengWangKac.BernsteinBasic
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral reduction of the Bernstein Hessian terms

Diagonalize the frozen logarithmic Hessian. Expressing the two contractions
in this basis avoids differentiating a chosen square root of the diffusion
matrix. Only the quadratic forms need to be differentiable.
-/

noncomputable section
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {C c : ℝ} {H : Velocity →L[ℝ] Velocity}

/-- Spectral formulas for the frozen Hessian and its dissipation, both
valid simultaneously for every diffusion frame. -/
theorem frameHessian_spectral (hH : ∀ x y, ⟪H x, y⟫_ℝ = ⟪H y, x⟫_ℝ) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ Velocity) (μ : Fin 3 → ℝ), ∀ σ : DiffusionFrame,
      frameHessian σ H = (∑ i, μ i * frameQuadratic σ (e i)) ∧
      (∑ k, ‖H (σ k)‖ ^ 2) = ∑ i, μ i ^ 2 * frameQuadratic σ (e i) := by
  have hs : H.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ
    rw [hH, real_inner_comm (H y)]
  let e := hs.eigenvectorBasis finrank_euclideanSpace_fin
  let μ := hs.eigenvalues finrank_euclideanSpace_fin
  have he (i) : H (e i) = μ i • e i := hs.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  have hco (u : Velocity) (i : Fin 3) : ⟪H u, e i⟫_ℝ = μ i * ⟪e i, u⟫_ℝ := by
    rw [hH, he, real_inner_smul_left]
  have h₁ (u : Velocity) : ⟪H u, u⟫_ℝ = ∑ i, μ i * ⟪e i, u⟫_ℝ ^ 2 := by
    rw [← e.sum_inner_mul_inner (H u) u]
    simp only [hco, sq, mul_assoc]
  have h₂ (u : Velocity) : ‖H u‖ ^ 2 = ∑ i, μ i ^ 2 * ⟪e i, u⟫_ℝ ^ 2 := by
    rw [← e.sum_sq_inner_left (H u)]
    simp only [hco, mul_pow]
  refine ⟨e, μ, fun σ => ?_⟩
  simp only [frameHessian, h₁, h₂, frameQuadratic, Finset.mul_sum]
  exact ⟨Finset.sum_comm, Finset.sum_comm⟩

namespace LandauAnisotropicBounds

theorem hessian_differentiable (h : LandauAnisotropicBounds f C c)
    (H : Velocity →L[ℝ] Velocity) (hH : ∀ x y, ⟪H x, y⟫_ℝ = ⟪H y, x⟫_ℝ)
    (σ : Velocity → DiffusionFrame) (hσ : ∀ x q, frameQuadratic (σ x) q = landauQuadratic f x q) :
    Differentiable ℝ (fun x => frameHessian (σ x) H) := by
  obtain ⟨e, μ, hs⟩ := frameHessian_spectral hH
  simp_rw [fun x => (hs (σ x)).1, hσ]
  exact Differentiable.fun_sum fun i _ => (h.differentiable (e i)).const_mul _

/-- Absorption of both Hessian terms in Lemma 2.4. -/
theorem hessian_absorb (h : LandauAnisotropicBounds f C c)
    (H : Velocity →L[ℝ] Velocity) (hH : ∀ x y, ⟪H x, y⟫_ℝ = ⟪H y, x⟫_ℝ)
    (σ : Velocity → DiffusionFrame) (hσ : ∀ x q, frameQuadratic (σ x) q = landauQuadratic f x q)
    (v p : Velocity) :
    -2 * (∑ i, ‖H (σ v i)‖ ^ 2) + 2 * fderiv ℝ (fun x => frameHessian (σ x) H) v p ≤
      12 * C ^ 2 / c ^ 2 * landauQuadratic f v p := by
  obtain ⟨e, μ, hs⟩ := frameHessian_spectral hH
  have hd : HasFDerivAt (fun x => frameHessian (σ x) H)
      (∑ i, μ i • fderiv ℝ (fun x => landauQuadratic f x (e i)) v) v := by
    simp_rw [fun x => (hs (σ x)).1, hσ]
    exact HasFDerivAt.fun_sum fun i _ => ((h.differentiable (e i) v).hasFDerivAt.const_mul (μ i))
  rw [hd.fderiv, (hs (σ v)).2]
  simp only [hσ, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact h.spectral_absorb e μ e.orthonormal.1 v p

end LandauAnisotropicBounds

end FengWangKac
