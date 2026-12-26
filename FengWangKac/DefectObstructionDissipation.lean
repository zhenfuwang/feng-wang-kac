import FengWangKac.DefectObstruction
import FengWangKac.SpatialIntegrability

/-!
# The classical angular dissipation in the counterexample

The boundary of the hard energy restriction has zero volume. At interior
points away from collision the ordinary score of the singular law is
radial in the relative variable, so it contributes nothing to the
collision form. Its classical relative dissipation is therefore finite.
No distributional full score is asserted for this density.
-/

noncomputable section
open MeasureTheory Real Metric Filter Set
open scoped Topology

namespace FengWangKac.DefectObstruction

/-- The energy threshold from the Gaussian tilt contains the example's support
for every admissible choice of the initial bounds. -/
theorem threshold_ge_five {a : InitialBounds} {f : Velocity → ℝ} (h : InitialDensity a f) :
    5 ≤ energyThreshold a.L₀ := by
  let θ := energyTilt a.L₀
  have hθ : 0 < θ := div_pos zero_lt_one (mul_pos (by norm_num) a.gaussian_pos)
  have hi : Integrable f := Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)
  have he : Integrable (fun v => ‖v‖ ^ 2 * f v) :=
    Integrable.of_integral_ne_zero (h.energy.trans_ne (by norm_num))
  obtain ⟨ht,hm⟩ := tiltedDensity_of_gaussian a.gaussian_pos hi
    (ae_of_all _ h.nonneg) (ae_of_all _ h.gaussian)
  have hle : 2 * θ * 3 ≤ gaussianMomentBound a.L₀ := by
    rw [← h.energy, ← integral_const_mul]
    refine le_trans (integral_mono (he.const_mul (2*θ)) ht ?_) hm
    intro v
    change 2 * θ * (‖v‖ ^ 2 * f v) ≤ exp (2 * θ * bracket v ^ 2) * f v
    rw [← mul_assoc,bracket_sq]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [hθ,add_one_le_exp (2*θ*(1+‖v‖^2))]) (h.nonneg _)
  rw [energyThreshold, ← sub_le_iff_le_add', le_div_iff₀ hθ]
  linarith only [hle,hθ]

theorem support_at_threshold {a : InitialBounds} (h : InitialDensity a gaussian) :
    Function.support density ⊆ lowEnergy (energyThreshold a.L₀) 2 := by
  intro V hv
  exact (show energy V ≤ 5 * (2:ℕ) from density_support hv).trans
    (mul_le_mul_of_nonneg_right (threshold_ge_five h) (by positivity))

private theorem boundary_null :
    ∀ᵐ V : Configuration 2 ∂volume, energy V ≠ 10 := by
  have he : ∀ᵐ p : Velocity × Velocity ∂volume.prod volume,
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≠ 8 := by
    refine (Measure.ae_prod_iff_ae_ae
      (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet).mpr ?_
    filter_upwards with v
    have h : ∀ᵐ w : Velocity ∂volume, w ∉ sphere (0:Velocity) (√(8 - ‖v‖ ^ 2)) :=
      ae_iff.mpr (by simpa only [not_not, Set.setOf_mem_eq] using
        Measure.addHaar_sphere volume (0:Velocity) (√(8 - ‖v‖ ^ 2)))
    filter_upwards [h] with w hw
    intro he
    change ‖v‖ ^ 2 + ‖w‖ ^ 2 = 8 at he
    apply hw
    rw [mem_sphere,dist_zero_right,show 8 - ‖v‖ ^ 2 = ‖w‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg _)]
  filter_upwards [(volume_preserving_finTwoArrow Velocity).quasiMeasurePreserving.ae he] with V hV
  change ‖V 0‖ ^ 2 + ‖V 1‖ ^ 2 ≠ 8 at hV
  rw [energy,Fin.sum_univ_two,bracket_sq,bracket_sq]
  exact fun he => hV (by linarith)

private def radialLog (s : ℝ) := log (mass⁻¹ * s⁻¹)

private theorem relative_score {i j : Fin 2} {V : Configuration 2}
    (hij : i ≠ j) (hV : V i ≠ V j) (he : energy V < 10) :
    relativeScore density (tensorDensity gaussian) V i =
      (2 * deriv radialLog (separationSq i j V)) • (V i - V j) - productScore gaussian V i := by
  have hs : 0 < separationSq i j V := pow_pos (norm_sub_pos_iff.mpr hV) _
  have hd : DifferentiableAt ℝ radialLog (separationSq i j V) :=
    ((differentiableAt_const _).mul (differentiableAt_fun_id.inv hs.ne')).log
      (mul_pos (inv_pos.mpr mass_pos) (inv_pos.mpr hs)).ne'
  let g := fun W : Configuration 2 => log (density W / tensorDensity gaussian W)
  let r := radialLog ∘ separationSq i j
  let p := logTensor (N := 2) gaussian
  have hr : DifferentiableAt ℝ r V :=
    hd.comp V ((contDiff_separationSq i j).differentiable (by simp) V)
  have hp : DifferentiableAt ℝ p V := by
    have h := gaussian_smooth.differentiable (by simp)
    exact (show DifferentiableAt ℝ (tensorDensity gaussian) V by unfold tensorDensity; fun_prop).log
      (tensorDensity_pos gaussian_pos V).ne'
  have hsep (W : Configuration 2) : ‖W 0 - W 1‖ ^ 2 = separationSq i j W := by
    fin_cases i <;> fin_cases j <;> simp_all [separationSq, norm_sub_rev]
  have hloc : g =ᶠ[𝓝 V] r - p := by
    filter_upwards [continuous_energy.continuousAt.eventually (gt_mem_nhds he),
      (contDiff_separationSq i j).continuous.continuousAt.eventually (lt_mem_nhds hs)]
      with W hW hz
    have hmem : W ∈ lowEnergy 5 2 := by
      change energy W ≤ 5 * (2:ℕ)
      norm_num
      exact hW.le
    unfold g r p
    rw [density, raw, indicator_of_mem hmem,hsep, log_div
      (mul_pos (inv_pos.mpr mass_pos) (inv_pos.mpr hz)).ne' (tensorDensity_pos gaussian_pos W).ne']
    rfl
  change particleGradient g i V = _
  have hg : DifferentiableAt ℝ g V := (hr.sub hp).congr_of_eventuallyEq hloc
  have hpg : particleGradient g i V = particleGradient r i V - particleGradient p i V := by
    ext k
    rw [PiLp.sub_apply,particleGradient_apply hg,particleGradient_apply hr,particleGradient_apply hp,
      hloc.fderiv_eq, fderiv_sub hr hp, ContinuousLinearMap.sub_apply]
  rw [hpg,show particleGradient r i V = _ from particleGradient_separation hij hd,
    show particleGradient p i V = _ from particleGradient_logTensor gaussian_pos V i]
  rfl

private theorem cost_eq {V : Configuration 2} (hV : V 0 ≠ V 1) (he : energy V < 10) :
    collisionForm V (relativeScore density (tensorDensity gaussian) V) =
      collisionForm V (productScore gaussian V) := by
  have h₀ := relative_score (i := 0) (j := 1) (by decide) hV he
  have h₁ := relative_score (i := 1) (j := 0) (by decide) hV.symm he
  have hc : cross (V 0 - V 1)
      (relativeScore density (tensorDensity gaussian) V 0 -
        relativeScore density (tensorDensity gaussian) V 1) =
      -cross (V 0 - V 1) (productScore gaussian V 0 - productScore gaussian V 1) := by
    rw [h₀,h₁,← neg_sub (V 0) (V 1)]
    generalize V 0 - V 1 = z
    simp only [map_sub, map_smul, map_neg, cross_self_eq_zero, neg_zero, smul_zero]
    abel
  simp only [collisionForm,Finset.sum_filter,Fin.sum_univ_two]
  norm_num [pairCost]
  rw [coulomb_quadratic,coulomb_quadratic,hc,norm_neg]

/-- The pointwise, almost-everywhere score used in the classical formula for
relative dissipation has integrable collision energy in this example. -/
theorem relative_dissipation_integrable :
    Integrable (dissipationDensity density (relativeScore density (tensorDensity gaussian))) := by
  obtain ⟨a,h⟩ := gaussian_initial
  have hi := integrable_productScore_form h.fluxBounds gaussian_entropy_pair.integrable_left
    density_support
  refine (hi.div_const (2:ℝ)).congr ?_
  filter_upwards [boundary_null,ae_velocities_ne (show (0 : Fin 2) ≠ 1 by decide)] with V he hv
  by_cases hz : density V = 0
  · simp [dissipationDensity,hz]
  have hV : energy V ≤ 5 * (2:ℕ) := density_support hz
  norm_num at hV
  simp [dissipationDensity,cost_eq hv (hV.lt_of_ne he)]

/-- The obstruction persists at the precise threshold in Lemma 3.2, even
with finite entropy and finite classical relative dissipation. -/
theorem obstruction_at_threshold :
    ∃ (a : InitialBounds) (f : Velocity → ℝ) (F : Configuration 2 → ℝ),
      InitialDensity a f ∧ EntropyPair F (tensorDensity f) ∧
      Function.support F ⊆ lowEnergy (energyThreshold a.L₀) 2 ∧
      Integrable (dissipationDensity F (relativeScore F (tensorDensity f))) ∧
      (∫⁻ V, ENNReal.ofReal (meanFieldDefect f V * F V)) = ⊤ ∧
      (∫⁻ V, ENNReal.ofReal (-(meanFieldDefect f V * F V))) = ⊤ := by
  obtain ⟨a,h⟩ := gaussian_initial
  exact ⟨a,gaussian,density,h,gaussian_entropy_pair,support_at_threshold h,
    relative_dissipation_integrable,both_parts_infinite⟩

end FengWangKac.DefectObstruction
