import FengWangKac.CollisionIntegrability

/-!
# Two independent particle separations

Two different unordered edges may meet at a vertex. At least one endpoint
of the first edge is free of the second edge, so two successive invertible
changes of coordinates realize the two separations as distinct coordinates.
This proves local integrability of the product of their inverse squares in
dimension three, even near a simultaneous collision.
-/

noncomputable section
open MeasureTheory Metric Set

namespace FengWangKac.DiagonalEnergy

variable {N : ℕ} {i j k l : Fin N}

private def change (hij : i ≠ j) : Configuration N ≃ₗ[ℝ] Configuration N :=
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
      funext a
      by_cases h : a = i
      · subst a
        simp [T, add_sub_add_comm]
      · simp [T, Function.update_of_ne h]
    map_smul' := by
      intro c V
      funext a
      by_cases h : a = i
      · subst a
        simp [T, smul_sub]
      · simp [T, Function.update_of_ne h] }

private theorem integrable_comp (e : Configuration N ≃ₗ[ℝ] Configuration N)
    {g : Configuration N → ℝ} (hg : Integrable g) : Integrable (g ∘ e) := by
  apply (integrable_map_equiv e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv g).mp
  change Integrable g (Measure.map e.toLinearMap volume)
  have hdet : LinearMap.det e.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact e.det.ne_zero
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet]
  exact hg.smul_measure ENNReal.ofReal_ne_top

private theorem mixed_free (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l)
    {K : Set (Configuration N)} (hK : IsCompact K) :
    IntegrableOn (fun V => (‖V i - V j‖ ^ 2)⁻¹ * (‖V k - V l‖ ^ 2)⁻¹) K := by
  let e := (change hij).trans (change hkl)
  have he (V : Configuration N) : e V i = V j - V i ∧ e V k = V l - V k := by
    simp [e, change, Function.update_of_ne hik, Function.update_of_ne hik.symm,
      Function.update_of_ne hil.symm]
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn e.toContinuousLinearEquiv.continuous.continuousOn
  let g := fun a : Fin N => (closedBall (0 : Velocity) R).indicator (fun v =>
    (if a = i then (‖v‖ ^ 2)⁻¹ else (1 : ℝ)) * (if a = k then (‖v‖ ^ 2)⁻¹ else (1 : ℝ)))
  have hg (a : Fin N) : Integrable (g a) := by
    by_cases hi : a = i
    · subst a
      simpa [g,hik] using integrable_inverse_square_ball R
    by_cases hk : a = k
    · subst a
      simpa [g,hik.symm] using integrable_inverse_square_ball R
    simp only [g,if_neg hi,if_neg hk,one_mul]
    exact (integrableOn_const (isCompact_closedBall _ _).measure_ne_top).integrable_indicator
      measurableSet_closedBall
  have hg' : Integrable (fun V : Configuration N => ∏ a, g a (V a)) :=
    Integrable.fintype_prod (μ := fun _ => volume) hg
  refine (integrable_comp e hg').integrableOn.congr_fun ?_ hK.measurableSet
  intro V hV
  have hmem (a : Fin N) : e V a ∈ closedBall (0 : Velocity) R := by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_pi_norm (e V) a).trans (hR V hV)
  simp only [Function.comp_apply,g,indicator_of_mem (hmem _),Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq' _ i,Finset.prod_ite_eq' _ k]
  simp [he V, norm_sub_rev (V i) (V j), norm_sub_rev (V k) (V l)]

/-- The ordering ensures that the two pairs are distinct as unordered
edges. No separation of their common vertex is needed. -/
theorem integrableOn_mixed_inverse_square (hij : i < j) (hkl : k < l)
    (hne : (i,j) ≠ (k,l)) {K : Set (Configuration N)} (hK : IsCompact K) :
    IntegrableOn (fun V => (‖V i - V j‖ ^ 2)⁻¹ * (‖V k - V l‖ ^ 2)⁻¹) K := by
  by_cases h : i ≠ k ∧ i ≠ l
  · exact mixed_free hij.ne hkl.ne h.1 h.2 hK
  have hn : i ≠ k ∨ j ≠ l := by simpa only [Ne,Prod.mk.injEq, not_and_or] using hne
  have hjk : j ≠ k := by omega
  have hjl : j ≠ l := by omega
  have he (V : Configuration N) := norm_sub_rev (V j) (V i)
  simpa only [he] using mixed_free hij.ne' hkl.ne hjk hjl hK

end FengWangKac.DiagonalEnergy
