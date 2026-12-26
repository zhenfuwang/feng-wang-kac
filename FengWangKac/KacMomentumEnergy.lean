import FengWangKac.WeakLocalizationGenerator
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Joint conservation of momentum and kinetic energy

The joint invariant in Section 1.2 uses the unshifted sum of squared
speeds. The momentum contributions to the two particle gradients agree,
and the difference of the energy contributions is radial. Hence every
smooth function of the joint invariant has zero pair flux. Compact tests
determine the full joint law, including for initial data without moments.
-/

noncomputable section
open MeasureTheory InnerProductSpace Finset Real
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ}

def momentumEnergy (V : Configuration N) : Velocity × ℝ :=
  (∑ i, V i, ∑ i, ‖V i‖ ^ 2)

theorem energy_eq_momentumEnergy (V : Configuration N) :
    energy V = N + (momentumEnergy V).2 := energy_eq V

theorem contDiff_momentumEnergy : ContDiff ℝ ∞ (momentumEnergy (N := N)) :=
  (ContDiff.sum fun i _ => contDiff_apply ℝ Velocity i).prodMk
    (ContDiff.sum fun i _ => ContDiff.norm_sq ℝ (contDiff_apply ℝ Velocity i))

variable {ψ : Velocity × ℝ → ℝ}

theorem hasCompactSupport_comp_momentumEnergy (hk : HasCompactSupport ψ) :
    HasCompactSupport (ψ ∘ momentumEnergy (N := N)) := by
  obtain ⟨R,hR⟩ := ((show IsCompact (tsupport ψ) from hk).image continuous_snd).bddAbove
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Configuration N) (√(N + R))) ?_
  intro V hV
  have he : ‖V‖ ^ 2 ≤ N + R := by
    refine (norm_sq_le_energy V).trans ?_
    rw [energy_eq_momentumEnergy]
    exact add_le_add_left (hR (Set.mem_image_of_mem _ (subset_tsupport ψ hV))) _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans he)).mpr he

private theorem invariant_update (V : Configuration N) (i : Fin N) :
    HasFDerivAt (fun v => momentumEnergy (Function.update V i v))
      ((ContinuousLinearMap.id ℝ Velocity).prod (2 • innerSL ℝ (V i))) (V i) := by
  have he (v : Velocity) : momentumEnergy (Function.update V i v) =
      ((∑ j ∈ univ.erase i, V j) + v,(∑ j ∈ univ.erase i, ‖V j‖ ^ 2) + ‖v‖ ^ 2) := by
    apply Prod.ext <;> simp only [momentumEnergy] <;>
      rw [← sum_erase_add _ _ (mem_univ i), Function.update_self] <;>
      congr 1 <;> exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp_rw [he]
  exact ((hasFDerivAt_id (𝕜 := ℝ) (V i)).const_add _).prodMk
    ((hasStrictFDerivAt_norm_sq (V i)).hasFDerivAt.const_add _)

theorem particleGradient_sub_momentumEnergy (hψ : Differentiable ℝ ψ)
    (i j : Fin N) (V : Configuration N) :
    particleGradient (ψ ∘ momentumEnergy) i V - particleGradient (ψ ∘ momentumEnergy) j V =
      (2 * fderiv ℝ ψ (momentumEnergy V) (0,1)) • (V i - V j) := by
  have hp (i : Fin N) (p : Velocity) :
      ⟪particleGradient (ψ ∘ momentumEnergy) i V,p⟫_ℝ =
        fderiv ℝ ψ (momentumEnergy V) (p, 2 * ⟪V i,p⟫_ℝ) := by
    have h := ((hψ _).hasFDerivAt.comp (V i) (invariant_update V i)).fderiv
    rw [Function.update_eq_self] at h
    rw [particleGradient,gradient,toDual_symm_apply]
    change fderiv ℝ (ψ ∘ fun v => momentumEnergy (Function.update V i v)) (V i) p = _
    rw [h,ContinuousLinearMap.comp_apply]
    simp [two_smul, two_mul]
  apply ext_inner_right ℝ
  intro p
  rw [inner_sub_left,hp,hp,← map_sub,real_inner_smul_left,inner_sub_left]
  have he : ((p, 2 * ⟪V i,p⟫_ℝ) : Velocity × ℝ) - (p, 2 * ⟪V j,p⟫_ℝ) =
      (2 * (⟪V i,p⟫_ℝ - ⟪V j,p⟫_ℝ)) • ((0,1) : Velocity × ℝ) := by
    ext <;> simp [mul_sub]
  rw [he,map_smul,smul_eq_mul]
  ring

theorem kacPairFlux_comp_momentumEnergy (hψ : Differentiable ℝ ψ) (i j : Fin N) :
    kacPairFlux (ψ ∘ momentumEnergy) i j = 0 := by
  funext V
  rw [kacPairFlux,particleGradient_sub_momentumEnergy hψ]
  have hc (z : Velocity) (a : ℝ) : coulomb z (a • z) = a • coulomb z z := by
    rw [coulomb,coulomb,real_inner_smul_right,mul_div_assoc,mul_smul,← smul_sub,smul_comm]
  rw [hc,coulomb_radial,smul_zero]
  rfl

theorem kacGenerator_comp_momentumEnergy (hψ : Differentiable ℝ ψ) (V : Configuration N) :
    kacGenerator (ψ ∘ momentumEnergy) V = 0 := by
  simp [kacGenerator,kacPairFlux_comp_momentumEnergy hψ,particleDivergence,particleGradient,
    gradient_fun_const]

/-- Smooth compact tests identify two finite measures, by comparing their
densities relative to the sum of the two measures. -/
private theorem measure_eq {μ ν : Measure (Velocity × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ ψ : Velocity × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, ψ x ∂μ) = ∫ x, ψ x ∂ν) : μ = ν := by
  let ρ := μ + ν
  have hm : μ ≪ ρ := Measure.absolutelyContinuous_of_le (fun _ => le_self_add)
  have hn : ν ≪ ρ := Measure.absolutelyContinuous_of_le (fun _ => le_add_self)
  have hd (ξ : Measure (Velocity × ℝ)) [IsFiniteMeasure ξ] (hl : ξ ≪ ρ) :
      ρ.withDensity (ξ.rnDeriv ρ) = ξ := by
    simpa only [Measure.singularPart_eq_zero_of_ac hl,zero_add] using
      Measure.singularPart_add_rnDeriv ξ ρ
  have hi (ξ : Measure (Velocity × ℝ)) [IsFiniteMeasure ξ] :
      Integrable (fun x => (ξ.rnDeriv ρ x).toReal) ρ :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne
  have he : ∀ᵐ x ∂ρ, (μ.rnDeriv ρ x).toReal = (ν.rnDeriv ρ x).toReal := by
    refine ae_eq_of_integral_contDiff_smul_eq
      (hi μ).locallyIntegrable (hi ν).locallyIntegrable ?_
    intro ψ hψ hk
    have hx (ξ : Measure (Velocity × ℝ)) [IsFiniteMeasure ξ] (hl : ξ ≪ ρ) :
        (∫ x, ψ x • (ξ.rnDeriv ρ x).toReal ∂ρ) = ∫ x, ψ x ∂ξ := by
      simp_rw [smul_eq_mul,mul_comm (ψ _),← smul_eq_mul]
      rw [← integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
        (Measure.rnDeriv_lt_top _ _),hd _ hl]
    rw [hx μ hm,hx ν hn,h ψ hψ hk]
  have he' : μ.rnDeriv ρ =ᵐ[ρ] ν.rnDeriv ρ := by
    filter_upwards [he,Measure.rnDeriv_lt_top μ ρ,Measure.rnDeriv_lt_top ν ρ] with x hx h₁ h₂
    exact (ENNReal.toReal_eq_toReal_iff' h₁.ne h₂.ne).mp hx
  exact (hd μ hm).symm.trans
    ((withDensity_congr_ae he').trans (hd ν hn))

/-- The joint distribution of total momentum and total kinetic energy. -/
def momentumEnergyLaw (D : Configuration N → ℝ) : Measure (Velocity × ℝ) :=
  (volume.withDensity (fun V => ENNReal.ofReal (D V))).map momentumEnergy

variable {D : Configuration N → ℝ}

theorem momentumEnergyLaw_finite (hi : Integrable D) : IsFiniteMeasure (momentumEnergyLaw D) := by
  letI := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  unfold momentumEnergyLaw
  infer_instance

theorem integral_momentumEnergyLaw (hi : Integrable D) (hp : ∀ᵐ V ∂volume, 0 ≤ D V)
    (hψ : Measurable ψ) :
    (∫ x, ψ x ∂momentumEnergyLaw D) = ∫ V, ψ (momentumEnergy V) * D V := by
  unfold momentumEnergyLaw
  rw [integral_map contDiff_momentumEnergy.continuous.measurable.aemeasurable
      hψ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hp] with V hV
  rw [ENNReal.toReal_ofReal hV,smul_eq_mul,mul_comm]

theorem integrable_momentumEnergyLaw_iff (hi : Integrable D) (hp : ∀ᵐ V ∂volume, 0 ≤ D V)
    (hψ : Measurable ψ) :
    Integrable ψ (momentumEnergyLaw D) ↔ Integrable (fun V => ψ (momentumEnergy V) * D V) := by
  unfold momentumEnergyLaw
  rw [integrable_map_measure hψ.aestronglyMeasurable
      contDiff_momentumEnergy.continuous.measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul₀' hi.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [hp] with V hV
  rw [ENNReal.toReal_ofReal hV,smul_eq_mul,mul_comm]
  rfl

namespace IsWeakKacSolution

variable {F : ℝ → Configuration N → ℝ} {t : ℝ}

theorem momentumEnergyLaw_eq (h : IsWeakKacSolution F) (ht : 0 ≤ t) :
    momentumEnergyLaw (F t) = momentumEnergyLaw (F 0) := by
  letI := momentumEnergyLaw_finite (h.integrable ht)
  letI := momentumEnergyLaw_finite (h.integrable le_rfl)
  apply measure_eq
  intro ψ hψ hk
  rw [integral_momentumEnergyLaw (h.integrable ht) (h.nonneg t ht) hψ.continuous.measurable,
    integral_momentumEnergyLaw (h.integrable le_rfl) (h.nonneg 0 le_rfl) hψ.continuous.measurable]
  have he := (h.weak (ψ ∘ momentumEnergy) (hψ.comp contDiff_momentumEnergy)
    (hasCompactSupport_comp_momentumEnergy hk) t ht).2.2
  simpa only [kacGenerator_comp_momentumEnergy (hψ.differentiable (by simp)),zero_mul,
    integral_zero,intervalIntegral.integral_zero,add_zero,Function.comp_apply] using he

theorem preservesMomentumEnergyLaw (h : IsWeakKacSolution F) (ht : 0 ≤ t)
    (ψ : Velocity × ℝ → ℝ) (hψ : Measurable ψ)
    (hi : Integrable (fun V => ψ (momentumEnergy V) * F 0 V)) :
    Integrable (fun V => ψ (momentumEnergy V) * F t V) ∧
    (∫ V, ψ (momentumEnergy V) * F t V) = ∫ V, ψ (momentumEnergy V) * F 0 V := by
  constructor
  · rw [← integrable_momentumEnergyLaw_iff (h.integrable ht) (h.nonneg t ht) hψ,
      h.momentumEnergyLaw_eq ht,
      integrable_momentumEnergyLaw_iff (h.integrable le_rfl) (h.nonneg 0 le_rfl) hψ]
    exact hi
  · rw [← integral_momentumEnergyLaw (h.integrable ht) (h.nonneg t ht) hψ,
      h.momentumEnergyLaw_eq ht,
      integral_momentumEnergyLaw (h.integrable le_rfl) (h.nonneg 0 le_rfl) hψ]

end IsWeakKacSolution
end FengWangKac
