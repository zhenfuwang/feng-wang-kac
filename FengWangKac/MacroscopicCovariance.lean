import FengWangKac.MacroscopicForm

/-!
# Covariance and its eigenvalues in moment coordinates

For an empirical average the Schur complement S − nnᵀ/m is exactly the
operator of Proposition 5.8. Symmetrizing the second moment extends the
formula to all thirteen coordinates, including nonsymmetric perturbations.
-/

noncomputable section
open Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ}

private def rawCovariance (z : MacroMoments) : Velocity →ₗ[ℝ] Velocity :=
  ∑ i, ∑ j, (macroSecond z i j - macroMomentum z i * macroMomentum z j / macroMass z) •
    (innerₗ Velocity (EuclideanSpace.single i 1)).smulRight (EuclideanSpace.single j 1)

/-- The covariance Q, with its symmetric part used for arbitrary moment data. -/
def macroCovariance (z : MacroMoments) : Velocity →ₗ[ℝ] Velocity :=
  (2 : ℝ)⁻¹ • (rawCovariance z + LinearMap.adjoint (rawCovariance z))

theorem macroCovariance_symmetric (z : MacroMoments) : (macroCovariance z).IsSymmetric := by
  intro u v
  simp only [macroCovariance, LinearMap.smul_apply, LinearMap.add_apply,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right, add_comm]

theorem macroCovariance_quadratic (z : MacroMoments) (u : Velocity) :
    ⟪macroCovariance z u, u⟫_ℝ =
      macroQuadratic z u - macroLinear z u ^ 2 / macroMass z := by
  have he : ⟪macroCovariance z u, u⟫_ℝ = ⟪rawCovariance z u, u⟫_ℝ := by
    rw [macroCovariance, LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_left,
      inner_add_left, LinearMap.adjoint_inner_left, real_inner_comm u]
    ring
  rw [he]
  simp only [rawCovariance, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    innerₗ_apply, sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left,
    map_one, one_mul, macroQuadratic, macroLinear, sq, sum_mul, mul_sum, sum_div,
    ← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

/-- The minimizing intercept in the affine square is n·u/m. -/
theorem macroCovariance_form {z : MacroMoments} (hm : macroMass z ≠ 0) (u : Velocity) :
    ⟪macroCovariance z u, u⟫_ℝ = macroForm (u, macroLinear z u / macroMass z) z := by
  rw [macroCovariance_quadratic, macroForm_apply]
  dsimp only
  field_simp
  ring

/-- The eigenvalues are ordered from largest to smallest. -/
def macroEigenvalues (z : MacroMoments) : Fin 3 → ℝ :=
  (macroCovariance_symmetric z).eigenvalues finrank_euclideanSpace_fin

def macroKappa (z : MacroMoments) : ℝ := macroEigenvalues z 1 + macroEigenvalues z 2

theorem macroMass_empirical (V : Configuration N) :
    macroMass (macroEmpirical V) = (∑ i, particleWeights V i) / N := rfl

theorem macroMass_empirical_pos (hN : 0 < N) (V : Configuration N) :
    0 < macroMass (macroEmpirical V) := by
  rw [macroMass_empirical]
  exact div_pos (sum_pos (fun i _ => particleWeights_pos V i) ⟨⟨0,hN⟩, mem_univ _⟩)
    (by positivity)

theorem macroLinear_empirical (V : Configuration N) (u : Velocity) :
    macroLinear (macroEmpirical V) u = (∑ i, particleWeights V i * ⟪V i, u⟫_ℝ) / N := by
  simp only [particleWeights, ← macroLinear_vector, macroLinear, macroMomentum,
    macroEmpirical, macroVector, div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]

theorem macroCenter_empirical (hN : 0 < N) (V : Configuration N) (u : Velocity) :
    macroLinear (macroEmpirical V) u / macroMass (macroEmpirical V) =
      ⟪weightedMean (particleWeights V) V, u⟫_ℝ := by
  rw [macroLinear_empirical, macroMass_empirical,
    div_div_div_cancel_right₀ (by positivity : (N : ℝ) ≠ 0)]
  simp only [weightedMean, LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_left, sum_inner,
    div_eq_inv_mul]

/-- The two descriptions of the empirical covariance in Definition 5.1 coincide. -/
theorem macroCovariance_empirical (hN : 0 < N) (V : Configuration N) :
    macroCovariance (macroEmpirical V) =
      covarianceOperator (particleWeights V) (centered (particleWeights V) V) := by
  apply sub_eq_zero.mp
  apply ((macroCovariance_symmetric _).sub (covariance_symmetric _ _)).inner_map_self_eq_zero.mp
  intro u
  rw [LinearMap.sub_apply, inner_sub_left, macroCovariance_form
    (macroMass_empirical_pos hN V).ne', macroCenter_empirical hN, macroForm_empirical,
    covariance_quadratic]
  simp only [centered_apply, inner_sub_left, particleWeights, sub_self]

theorem macroKappa_empirical (hN : 0 < N) (V : Configuration N) :
    macroKappa (macroEmpirical V) =
      covarianceKappa (particleWeights V) (centered (particleWeights V) V) := by
  have he {A B : Velocity →ₗ[ℝ] Velocity} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
      (h : A = B) : hA.eigenvalues finrank_euclideanSpace_fin =
        hB.eigenvalues finrank_euclideanSpace_fin := by subst B; rfl
  have ha : macroEigenvalues (macroEmpirical V) =
      covarianceEigenvalues (particleWeights V) (centered (particleWeights V) V) :=
    he _ _ (macroCovariance_empirical hN V)
  rw [macroKappa, ha, covarianceKappa]

end FengWangKac
