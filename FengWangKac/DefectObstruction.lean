import FengWangKac.FisherPairBasic
import FengWangKac.DefectObstructionEntropy
import FengWangKac.DefectObstructionGaussian
import FengWangKac.MovingLog
import FengWangKac.SpatialProfile

/-!
# Why Proposition 3.5 needs an integrability domain

The two-particle density is proportional to the inverse square separation
on a compact energy set, relative to Lebesgue measure. It has finite
entropy against a smooth admissible product law. Nevertheless, both signs
of the integrand in the defect have infinite integral. This concerns
the ordinary Lebesgue interpretation for arbitrary densities. It does
not affect the estimate applied to laws with a weak relative score.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ContDiff

namespace FengWangKac.DefectObstruction

private def remainder (f : Velocity → ℝ) (V : Configuration 2) :=
  ⟪collisionFlux f (V 0) (V 1),logGradient f (V 0) - logGradient f (V 1)⟫_ℝ / 4 -
    (meanDefect f (V 0) + meanDefect f (V 1)) / 2

private theorem bounded_remainder {f : Velocity → ℝ} {G H K a : ℝ} (h : FluxBounds f G H)
    (hw : FluxWeight f K a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ V ∈ lowEnergy 5 2, |remainder f V| ≤ M := by
  let C := meanDefectScale G H K a
  let B := (3*G + 5*H)*10
  have hC : 0 ≤ C := abs_nonneg _
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B * (4*G + 4*G) / 4 + (C * 10 + C * 10) / 2,by positivity,?_⟩
  intro V hv
  have hE : energy V ≤ 5 * (2 : ℕ) := hv
  norm_num at hE
  have hs (i : Fin 2) : bracket (V i) ^ 2 ≤ 10 :=
    (Finset.single_le_sum (f := fun i => bracket (V i) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hE
  have hF : ‖collisionFlux f (V 0) (V 1)‖ ≤ B :=
    (h.flux_right _ _).trans (mul_le_mul_of_nonneg_left (hs 1) (by positivity))
  have hg (i : Fin 2) : ‖logGradient f (V i)‖ ≤ 4 * G := by
    have hl : bracket (V i) ≤ 4 := by nlinarith [hs i]
    rw [mul_comm]
    exact (h.gradient _).trans (mul_le_mul_of_nonneg_left hl hG)
  have hm (i : Fin 2) : |meanDefect f (V i)| ≤ C * 10 :=
    (h.meanDefect_bound hw _).trans (mul_le_mul_of_nonneg_left (hs i) hC)
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add
    (div_le_div_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hF ((norm_sub_le _ _).trans (add_le_add (hg 0) (hg 1))) (norm_nonneg _) hB))
      (by norm_num))
    (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hm 0) (hm 1))) zero_le_two)

theorem gaussian_entropy_pair : EntropyPair density (tensorDensity gaussian) :=
  entropy_pair gaussian_pos gaussian_smooth.continuous gaussian_mass

/-- The actual integrand, without Lean's convention for a nonintegrable integral. -/
def integrand (V : Configuration 2) := meanFieldDefect gaussian V * density V

private theorem signed_obstruction (σ : ℝ)
    (hd : ¬ Integrable (fun V => max 0 (σ * leading (V 0 - V 1) * raw V))) :
    ¬ Integrable (fun V => max 0 (σ * integrand V)) := by
  intro hi
  obtain ⟨a,hf⟩ := gaussian_initial
  obtain ⟨K,c,hw⟩ := gaussian_flux_weight
  obtain ⟨M,hM,h⟩ := bounded_remainder hf.fluxBounds hw
  let k := (3/5) * mass⁻¹
  have hk : 0 < k := mul_pos (by norm_num) (inv_pos.mpr mass_pos)
  have hm : Measurable (fun V : Configuration 2 => σ * leading (V 0 - V 1)) := by
    unfold leading
    fun_prop
  have hu := gaussian_entropy_pair.integrable_left.const_mul (|σ| * M)
  apply hd
  refine ((hi.add hu).div_const k).mono'
    (aemeasurable_const.max (hm.aemeasurable.mul raw_integrable.aemeasurable)).aestronglyMeasurable ?_
  filter_upwards [ae_velocities_ne (show (0 : Fin 2) ≠ 1 by decide)] with V hv
  have hp := density_nonneg V
  have heq : k * (σ * leading (V 0 - V 1) * raw V) =
      σ * integrand V - σ * remainder gaussian V * density V := by
    rw [integrand, two_particle_defect gaussian_score V hv]
    unfold k density remainder
    ring
  have he : -(σ * remainder gaussian V * density V) ≤ |σ| * M * density V := by
    by_cases hz : density V = 0
    · simp [hz]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h V (density_support hz)) (abs_nonneg _)) hp
  change ‖max 0 (σ * leading (V 0 - V 1) * raw V)‖ ≤
    (max 0 (σ * integrand V) + |σ| * M * density V) / k
  rw [Real.norm_of_nonneg (le_max_left _ _),le_div_iff₀ hk,mul_comm,mul_max_of_nonneg _ _ hk.le,
    mul_zero, heq]
  exact max_le (add_nonneg (le_max_left _ _) (by positivity))
    (by rw [sub_eq_add_neg]; exact add_le_add (le_max_right _ _) he)

theorem positive_not_integrable : ¬ Integrable (fun V => max 0 (integrand V)) := by
  simpa only [one_mul] using signed_obstruction 1 positive_raw

theorem negative_not_integrable : ¬ Integrable (fun V => max 0 (-integrand V)) := by
  simpa only [neg_one_mul] using signed_obstruction (-1) negative_raw

theorem not_integrable : ¬ Integrable integrand := by
  intro hi
  exact positive_not_integrable ((integrable_zero _ _ _).sup hi)

/-- This example does not satisfy the weak-score hypothesis of the defect theorem. -/
theorem no_weak_relative_score (P : Configuration 2 → Configuration 2) :
    ¬ HasWeakRelativeScore density gaussian P := by
  intro hp
  obtain ⟨a,hf⟩ := gaussian_initial
  obtain ⟨K,c,hw⟩ := gaussian_flux_weight
  have hg := contDiff_logGradient gaussian_pos
    (gaussian_smooth.of_le (WithTop.coe_le_coe.mpr (le_top (a := (1 + 1 : ℕ∞)))))
  exact not_integrable (hp.integrable_defect gaussian_entropy_pair.integrable_left
    gaussian_entropy_pair.nonneg density_support hf.fluxBounds
    (hf.fluxBounds.meanFlux_contDiff hw gaussian_smooth.continuous hg))

/-- Low energy and finite entropy alone do not define a Lebesgue defect,
even for N = 2 and a smooth, strictly positive admissible reference. -/
theorem obstruction :
    ∃ (a : InitialBounds) (f : Velocity → ℝ) (F : Configuration 2 → ℝ),
      InitialDensity a f ∧ ContDiff ℝ ∞ f ∧ EntropyPair F (tensorDensity f) ∧
      Function.support F ⊆ lowEnergy 5 2 ∧
      (¬ Integrable (fun V => max 0 (meanFieldDefect f V * F V))) ∧
      (¬ Integrable (fun V => max 0 (-(meanFieldDefect f V * F V)))) ∧
      (¬ Integrable (fun V => meanFieldDefect f V * F V)) := by
  obtain ⟨a,h⟩ := gaussian_initial
  exact ⟨a,gaussian,density,h,gaussian_smooth,gaussian_entropy_pair,density_support,
    positive_not_integrable,negative_not_integrable,not_integrable⟩


private theorem integrand_measurable : AEStronglyMeasurable integrand volume := by
  obtain ⟨a,hf⟩ := gaussian_initial
  obtain ⟨K,c,hw⟩ := gaussian_flux_weight
  have h := hf.fluxBounds
  have hd : Differentiable ℝ (meanFlux gaussian) := h.weightedFlux_diff hw
  have hm : Measurable (meanDefect gaussian) := by
    have hdiv : Measurable (velocityDivergence (meanFlux gaussian)) := by
      rw [show velocityDivergence (meanFlux gaussian) = FisherPair.trace ∘
        fderiv ℝ (meanFlux gaussian) from funext fun v => FisherPair.divergence_trace (hd v)]
      exact FisherPair.trace.continuous.measurable.comp (measurable_fderiv _ _)
    exact hdiv.add (hd.continuous.inner (𝕜 := ℝ) h.diff.continuous).measurable
  have hr : Measurable (remainder gaussian) := by
    have hg : Continuous (fun V : Configuration 2 =>
        logGradient gaussian (V 0) - logGradient gaussian (V 1)) :=
      (h.diff.continuous.comp (continuous_apply 0)).sub (h.diff.continuous.comp (continuous_apply 1))
    have hc : Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ) :=
      continuous_fst.inner continuous_snd
    exact ((hc.measurable.comp ((measurable_particleFlux h.diff.continuous 0 1).prodMk
      hg.measurable)).div_const 4).sub (((hm.comp (measurable_pi_apply 0)).add
        (hm.comp (measurable_pi_apply 1))).div_const 2)
  have hl : Measurable (fun V : Configuration 2 => (6/5) / 2 * leading (V 0 - V 1)) := by
    unfold leading
    fun_prop
  refine ((hl.add hr).aestronglyMeasurable.mul
    gaussian_entropy_pair.integrable_left.aestronglyMeasurable).congr ?_
  filter_upwards [ae_velocities_ne (show (0 : Fin 2) ≠ 1 by decide)] with V hv
  rw [integrand, two_particle_defect gaussian_score V hv]
  rfl

private theorem infinite_part {g : Configuration 2 → ℝ} (hg : AEStronglyMeasurable g volume)
    (hi : ¬ Integrable (fun V => max 0 (g V))) :
    (∫⁻ V, ENNReal.ofReal (g V)) = ⊤ := by
  by_contra h
  have hn : 0 ≤ᵐ[volume] (fun V => max 0 (g V)) := ae_of_all _ fun _ => le_max_left _ _
  refine hi ⟨(aemeasurable_const.max hg.aemeasurable).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  simpa using lt_top_iff_ne_top.mpr h

/-- Both sides of the formal difference defining the signed integral are infinite. -/
theorem both_parts_infinite :
    (∫⁻ V, ENNReal.ofReal (integrand V)) = ⊤ ∧
    (∫⁻ V, ENNReal.ofReal (-integrand V)) = ⊤ :=
  ⟨infinite_part integrand_measurable positive_not_integrable,
    infinite_part (g := fun V => -integrand V) integrand_measurable.neg negative_not_integrable⟩

end FengWangKac.DefectObstruction
