import FengWangKac.LandauBilinear
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# A diffusion frame for the convolved Coulomb matrix

At a single observation velocity, integrability of all quadratic forms
gives a symmetric linear operator by polarization. For a nonnegative
density its eigenvalues are nonnegative. Scaling each eigenvector by the
square root of its eigenvalue gives the three columns of a diffusion frame,
including when the operator has a kernel.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {v : Velocity}

/-- Finiteness of the convolved quadratic forms at the observation point. -/
def HasLandauCoefficient (f : Velocity → ℝ) (v : Velocity) : Prop :=
  ∀ p : Velocity, Integrable (fun w => ⟪p, coulomb (v - w) p⟫_ℝ * f w)

namespace HasLandauCoefficient

private theorem pointwise (v p q w : Velocity) :
    ⟪p,coulomb (v-w) q⟫_ℝ * f w =
      (⟪p+q,coulomb (v-w) (p+q)⟫_ℝ * f w -
       ⟪p,coulomb (v-w) p⟫_ℝ * f w - ⟪q,coulomb (v-w) q⟫_ℝ * f w) / 2 := by
  rw [coulomb_polarization]
  unfold landauKernel
  ring

theorem bilinear_integrable (h : HasLandauCoefficient f v) (p q : Velocity) :
    Integrable (fun w => ⟪p,coulomb (v-w) q⟫_ℝ * f w) := by
  simp only [pointwise (f := f) v p q]
  exact (((h (p+q)).sub (h p)).sub (h q)).div_const 2

theorem polarization (h : HasLandauCoefficient f v) (p q : Velocity) :
    landauBilinear f v p q =
      (landauQuadratic f v (p+q) - landauQuadratic f v p - landauQuadratic f v q) / 2 := by
  simp only [landauBilinear, pointwise (f := f) v p q, integral_div, landauQuadratic]
  have hi : Integrable (fun w => ⟪p+q,coulomb (v-w) (p+q)⟫_ℝ * f w -
      ⟪p,coulomb (v-w) p⟫_ℝ * f w) := (h (p+q)).sub (h p)
  rw [integral_sub hi (h q), integral_sub (h (p+q)) (h p)]

/-- Linear operator representing the convolved coefficient. -/
def operator (h : HasLandauCoefficient f v) : Velocity →ₗ[ℝ] Velocity where
  toFun p := ∑ i, landauBilinear f v p (EuclideanSpace.single i 1) • EuclideanSpace.single i 1
  map_add' p q := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [landauBilinear, inner_add_left, add_mul, integral_add
      (h.bilinear_integrable p (EuclideanSpace.single i 1))
      (h.bilinear_integrable q (EuclideanSpace.single i 1)), add_smul]
  map_smul' r p := by
    simp only [RingHom.id_apply, landauBilinear, real_inner_smul_left, mul_assoc,
      integral_const_mul, smul_sum, smul_smul]

theorem operator_inner (h : HasLandauCoefficient f v) (p q : Velocity) :
    ⟪h.operator p,q⟫_ℝ = landauBilinear f v p q := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (i) : e i = EuclideanSpace.single i 1 := EuclideanSpace.basisFun_apply _ _ _
  change ⟪∑ i, landauBilinear f v p (EuclideanSpace.single i 1) • EuclideanSpace.single i 1,
    q⟫_ℝ = _
  simp_rw [← he]
  simp only [sum_inner,real_inner_smul_left,landauBilinear,← integral_mul_const]
  rw [← integral_finset_sum _ (fun i _ => (h.bilinear_integrable p (e i)).mul_const ⟪e i,q⟫_ℝ)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [coulomb_symmetric, mul_right_comm _ (f w), ← sum_mul, e.sum_inner_mul_inner]

theorem symmetric (h : HasLandauCoefficient f v) : h.operator.IsSymmetric := by
  intro p q
  rw [real_inner_comm (h.operator q), operator_inner, operator_inner, h.polarization, h.polarization,
    add_comm p q]
  ring

theorem nonneg (h : HasLandauCoefficient f v) (hn : ∀ᵐ w ∂volume, 0 ≤ f w)
    (p : Velocity) : 0 ≤ ⟪h.operator p,p⟫_ℝ := by
  rw [operator_inner,landauBilinear]
  exact integral_nonneg_of_ae (hn.mono fun w hw => mul_nonneg (coulomb_nonneg _ _) hw)

end HasLandauCoefficient

theorem exists_landau_frame (hn : ∀ᵐ w ∂volume, 0 ≤ f w) (h : HasLandauCoefficient f v) :
    ∃ S : DiffusionFrame, ∀ p, frameQuadratic S p = landauQuadratic f v p := by
  let e := h.symmetric.eigenvectorBasis finrank_euclideanSpace_fin
  let μ := h.symmetric.eigenvalues finrank_euclideanSpace_fin
  have he (i) : h.operator (e i) = μ i • e i :=
    h.symmetric.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  have hμ (i) : 0 ≤ μ i := by
    have hi := h.nonneg hn (e i)
    rwa [he, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i,
      one_pow,mul_one] at hi
  refine ⟨fun i => √(μ i) • e i,fun p => ?_⟩
  change (∑ i, ⟪p,√(μ i) • e i⟫_ℝ ^ 2) = landauBilinear f v p p
  rw [← h.operator_inner, ← e.sum_inner_mul_inner (h.operator p) p]
  refine sum_congr rfl fun i _ => ?_
  rw [h.symmetric p (e i), he, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (e i) p, mul_pow, sq_sqrt (hμ i)]
  ring

end FengWangKac
