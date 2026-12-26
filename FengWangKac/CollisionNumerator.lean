import FengWangKac.ParticleCalculus
import FengWangKac.CollisionCancellation

/-!
# Smooth numerator of a Coulomb flux

Factoring the inverse cube of the pair separation leaves a smooth numerator
orthogonal to that separation. Its full derivative vanishes on the diagonal,
so every particle divergence cancels one inverse power there.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {P : Configuration N → Velocity} {i j : Fin N} {V : Configuration N}

/-- The numerator of the Coulomb projection, quadratic in the relative velocity. -/
def fluxNumerator (P : Configuration N → Velocity) (i j : Fin N)
    (V : Configuration N) : Velocity :=
  ‖V i - V j‖ ^ 2 • P V - ⟪V i - V j, P V⟫_ℝ • (V i - V j)

theorem fluxNumerator_orthogonal (P : Configuration N → Velocity) (i j : Fin N)
    (V : Configuration N) : ⟪V i - V j, fluxNumerator P i j V⟫_ℝ = 0 := by
  rw [fluxNumerator, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

/-- The identity holds also at coincidence with the totalized kernel convention. -/
theorem coulomb_eq_inv_cube_smul (P : Configuration N → Velocity) (i j : Fin N)
    (V : Configuration N) :
    coulomb (V i - V j) (P V) = (‖V i - V j‖ ^ 3)⁻¹ • fluxNumerator P i j V := by
  by_cases hv : V i - V j = 0
  · simp [hv]
  have hn := norm_ne_zero_iff.mpr hv
  rw [coulomb, fluxNumerator, smul_sub, smul_sub (‖V i - V j‖ ^ 3)⁻¹,
    smul_smul, smul_smul, smul_smul]
  congr 2 <;> field_simp

theorem contDiff_fluxNumerator (hP : ContDiff ℝ ∞ P) (i j : Fin N) :
    ContDiff ℝ ∞ (fluxNumerator P i j) := by
  have hz : ContDiff ℝ ∞ (fun W : Configuration N => W i - W j) :=
    (contDiff_apply ℝ Velocity i).sub (contDiff_apply ℝ Velocity j)
  exact ((hz.norm_sq ℝ).smul hP).sub ((hz.inner ℝ hP).smul hz)

theorem compact_fluxNumerator (hk : HasCompactSupport P) (i j : Fin N) :
    HasCompactSupport (fluxNumerator P i j) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (tsupport P) from hk) ?_
  intro W hw
  refine subset_tsupport P (show P W ≠ 0 from fun h => hw ?_)
  simp [fluxNumerator, h]

/-- Every first derivative vanishes because each term contains two factors
of the relative velocity. No division is used on the collision diagonal. -/
theorem hasFDerivAt_fluxNumerator_zero (hP : ContDiff ℝ ∞ P) (hV : V i = V j) :
    HasFDerivAt (fluxNumerator P i j) (0 : Configuration N →L[ℝ] Velocity) V := by
  let z := fun W : Configuration N => W i - W j
  have hz : DifferentiableAt ℝ z V := by unfold z; fun_prop
  have hz₀ : z V = 0 := sub_eq_zero.mpr hV
  have hp := (hP.differentiable (by simp) V).hasFDerivAt
  have h₁ := hz.hasFDerivAt.norm_sq.fun_smul hp
  have h₂ := (hz.hasFDerivAt.inner ℝ hp).fun_smul hz.hasFDerivAt
  convert h₁.fun_sub h₂ using 1
  ext W
  simp [hz₀]

/-- The divergence in any particle variable vanishes on the collision diagonal. -/
theorem particleDivergence_fluxNumerator_zero (hP : ContDiff ℝ ∞ P) (k : Fin N)
    (hV : V i = V j) : particleDivergence (fluxNumerator P i j) k V = 0 := by
  have h := hasFDerivAt_fluxNumerator_zero hP hV
  apply Finset.sum_eq_zero
  intro l _
  have he : HasFDerivAt (fun W => fluxNumerator P i j W l) (0 : Configuration N →L[ℝ] ℝ) V := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp V h
  rw [particleGradient_apply he.differentiableAt, he.fderiv]
  rfl

theorem integrable_divergence_fluxNumerator (hij : i ≠ j) (hP : ContDiff ℝ ∞ P)
    (hk : HasCompactSupport P) (k : Fin N) :
    Integrable (fun V => (‖V i - V j‖ ^ 3)⁻¹ * particleDivergence (fluxNumerator P i j) k V) :=
  integrable_cancelled_inverse_cube hij
    (contDiff_particleDivergence (contDiff_fluxNumerator hP i j) k)
    (compact_particleDivergence (contDiff_fluxNumerator hP i j) (compact_fluxNumerator hk i j) k)
    (fun _ hv => particleDivergence_fluxNumerator_zero hP k hv)

end FengWangKac
