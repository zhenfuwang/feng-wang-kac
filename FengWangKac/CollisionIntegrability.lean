import FengWangKac.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Module

/-!
# Local integrability at Coulomb collisions

The worst singularity in the adjoint generator on a smooth compactly
supported test is the inverse square separation. Polar integration in
dimension three cancels that power. An invertible linear change in one
particle coordinate transfers the estimate to configuration space.
-/

noncomputable section
open MeasureTheory Set Metric

namespace FengWangKac

theorem integrable_inverse_square_ball (R : ℝ) :
    Integrable ((closedBall (0 : Velocity) R).indicator (fun v => (‖v‖ ^ 2)⁻¹)) := by
  let g := (Iic R).indicator (fun r : ℝ => (r ^ 2)⁻¹)
  have heq : (closedBall (0 : Velocity) R).indicator (fun v => (‖v‖ ^ 2)⁻¹) =
      fun v => g ‖v‖ := by
    ext v
    simp [g, indicator, mem_closedBall]
  rw [heq, integrable_fun_norm_addHaar]
  have h : Integrable ((Icc 0 R).indicator (fun _ : ℝ => (1 : ℝ))) :=
    (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  refine h.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  by_cases hR : r ≤ R
  · simp [g, hR, hr'.le, Velocity, hr'.ne']
  · simp [g, hR]

variable {N : ℕ} {i j : Fin N}

private def relativeVelocityEquiv (hij : i ≠ j) : Configuration N ≃ₗ[ℝ] Configuration N :=
  let T := fun V : Configuration N => Function.update V i (V j - V i)
  have invol : Function.Involutive T := by
    intro V
    simp [T, Function.update_of_ne hij.symm]
  { toFun := T
    invFun := T
    left_inv := invol
    right_inv := invol
    map_add' := by
      intro V W
      ext k
      by_cases h : k = i
      · subst k
        simp [T]
        ring
      · simp [T, Function.update_of_ne h]
    map_smul' := by
      intro r V
      ext k
      by_cases h : k = i
      · subst k
        simp [T, mul_sub]
      · simp [T, Function.update_of_ne h] }

private theorem integrable_comp_equiv (e : Configuration N ≃ₗ[ℝ] Configuration N)
    {g : Configuration N → ℝ} (hg : Integrable g) : Integrable (g ∘ e) := by
  apply (integrable_map_equiv e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv g).mp
  change Integrable g (Measure.map e.toLinearMap volume)
  have hdet : LinearMap.det e.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact e.det.ne_zero
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet]
  exact hg.smul_measure ENNReal.ofReal_ne_top

/-- Local integrability of the inverse square of a pair separation. -/
theorem integrableOn_inverse_square_separation (hij : i ≠ j)
    {K : Set (Configuration N)} (hK : IsCompact K) :
    IntegrableOn (fun V => (‖V i - V j‖ ^ 2)⁻¹) K := by
  let e := relativeVelocityEquiv hij
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn e.toContinuousLinearEquiv.continuous.continuousOn
  let g := fun k : Fin N => (closedBall (0 : Velocity) R).indicator
    (fun v => if k = i then (‖v‖ ^ 2)⁻¹ else (1 : ℝ))
  have hg (k : Fin N) : Integrable (g k) := by
    by_cases h : k = i
    · simpa [g, h] using integrable_inverse_square_ball R
    · simp only [g, if_neg h]
      exact (integrableOn_const (isCompact_closedBall _ _).measure_ne_top).integrable_indicator
        measurableSet_closedBall
  have hg' : Integrable (fun V : Configuration N => ∏ k, g k (V k)) :=
    Integrable.fintype_prod (μ := fun _ => volume) hg
  refine (integrable_comp_equiv e hg').integrableOn.congr_fun ?_ hK.measurableSet
  intro V hV
  have hmem (k : Fin N) : e V k ∈ closedBall (0 : Velocity) R := by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_pi_norm (e V) k).trans (hR V hV)
  simp only [Function.comp_apply, g, indicator_of_mem (hmem _)]
  rw [Finset.prod_ite_eq' _ i]
  simp [e, relativeVelocityEquiv, norm_sub_rev (V i) (V j)]

end FengWangKac
