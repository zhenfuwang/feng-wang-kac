import FengWangKac.ScoreReference
import FengWangKac.ParticleCalculus
import FengWangKac.Cutoff

/-!
# Localizing the particle score by a function of energy

The logarithmic derivative of a nonnegative cutoff is used only where
it is positive. At other points the cutoff gradient vanishes. For
energy cutoffs the correction is in the null space of every collision.
-/

noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace ContDiff

namespace FengWangKac

variable {N : ℕ} {χ F : Configuration N → ℝ} {A : Configuration N → Configuration N}

/-- A representative of the absolute score on a normalized branch. -/
def localizedScore (χ : Configuration N → ℝ) (A : Configuration N → Configuration N)
    (V : Configuration N) (i : Fin N) : Velocity :=
  A V i + (χ V)⁻¹ • particleGradient χ i V

theorem localizedScore_mul (hn : ∀ V, 0 ≤ χ V) (A : Configuration N → Configuration N)
    (V : Configuration N) (i : Fin N) :
    χ V • localizedScore χ A V i = χ V • A V i + particleGradient χ i V := by
  unfold localizedScore
  rw [smul_add, smul_smul]
  by_cases h : χ V = 0
  · have hm : IsLocalMin (fun x => χ (Function.update V i x)) (V i) := by
      apply Filter.Eventually.of_forall
      intro x
      simp only [Function.update_eq_self, h]
      exact hn _
    rw [particleGradient, gradient, hm.fderiv_eq_zero, map_zero, smul_zero]
  · rw [mul_inv_cancel₀ h, one_smul]

private theorem compact_bound {E : Type*} [NormedAddCommGroup E] {X : Configuration N → E}
    (hc : Continuous X) (hk : HasCompactSupport X) :
    ∃ M, ∀ V, ‖X V‖ ≤ M := by
  obtain ⟨M,hM⟩ := hk.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 M, fun V => ?_⟩
  by_cases hx : X V = 0
  · rw [hx, norm_zero]; exact le_max_left _ _
  exact (hM V (subset_tsupport X hx)).trans (le_max_right _ _)

private theorem compact_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Configuration N → E} (hi : Integrable X) (hc : Continuous χ) (hk : HasCompactSupport χ) :
    Integrable (fun V => χ V • X V) := by
  obtain ⟨M,hM⟩ := compact_bound hc hk
  refine (hi.norm.const_mul M).mono'
    (hc.aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
  filter_upwards with V
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hM V) (norm_nonneg _)

private theorem compact_smul_right {X : Configuration N → Velocity}
    (hi : Integrable F) (hc : Continuous X) (hk : HasCompactSupport X) :
    Integrable (fun V => F V • X V) := by
  obtain ⟨M,hM⟩ := compact_bound hc hk
  refine (hi.norm.mul_const M).mono'
    (hi.aestronglyMeasurable.smul hc.aestronglyMeasurable) ?_
  filter_upwards with V
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hM V) (norm_nonneg _)

private theorem compact_inner_right {X Y : Configuration N → Velocity}
    (hi : Integrable X) (hc : Continuous Y) (hk : HasCompactSupport Y) :
    Integrable (fun V => ⟪X V,Y V⟫_ℝ) := by
  obtain ⟨M,hM⟩ := compact_bound hc hk
  have hm : AEStronglyMeasurable (fun V => ⟪X V,Y V⟫_ℝ) volume :=
    (continuous_fst.inner (𝕜 := ℝ) continuous_snd :
      Continuous (fun z : Velocity × Velocity => ⟪z.1, z.2⟫_ℝ)).comp_aestronglyMeasurable
        (hi.aestronglyMeasurable.prodMk hc.aestronglyMeasurable)
  refine (hi.norm.mul_const M).mono' hm ?_
  filter_upwards with V
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM V) (norm_nonneg _))

private theorem local_weighted_score (hn : ∀ V, 0 ≤ χ V) (F : Configuration N → ℝ)
    (A : Configuration N → Configuration N) (q : ℝ) (i : Fin N) (V : Configuration N) :
    localizedDensity χ F q V • localizedScore χ A V i =
      q⁻¹ • (χ V • F V • A V i + F V • particleGradient χ i V) := by
  rw [localizedDensity, div_eq_inv_mul, mul_smul, mul_smul, smul_comm (χ V) (F V),
    localizedScore_mul hn, smul_add, smul_comm (F V) (χ V)]

private theorem local_score_int (h : HasWeakScore F A) (hi : Integrable F)
    (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hn : ∀ V, 0 ≤ χ V)
    (q : ℝ) (i : Fin N) :
    Integrable (fun V => localizedDensity χ F q V • localizedScore χ A V i) := by
  have hg := compact_smul_right hi (contDiff_particleGradient hc i).continuous
    (compact_particleGradient (hc.differentiable (by simp)) hk i)
  simp only [local_weighted_score hn]
  exact ((compact_smul_left (h.integrable i) hc.continuous hk).add hg).fun_smul q⁻¹

private theorem local_div_int (hi : Integrable F) (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (i : Fin N) (X : Configuration N → Velocity)
    (hX : ContDiff ℝ 1 X) :
    Integrable (fun V => (χ V * particleDivergence X i V) * F V) := by
  let d := fun V => χ V * particleDivergence X i V
  have hdc : Continuous d := hc.continuous.mul (continuous_particleDivergence hX i)
  have hdk : HasCompactSupport d := hk.mul_right
  obtain ⟨M,hM⟩ := compact_bound hdc hdk
  exact hi.bdd_mul' hdc.aestronglyMeasurable (c := M) (ae_of_all _ hM)

private theorem local_div_eq (hc : Differentiable ℝ χ)
    (i : Fin N) (X : Configuration N → Velocity) (hX : ContDiff ℝ 1 X) (V : Configuration N) :
    particleDivergence (fun W => χ W • X W) i V * F V =
      (χ V * particleDivergence X i V) * F V +
        ⟪F V • particleGradient χ i V, X V⟫_ℝ := by
  rw [particleDivergence_smul (hc V) (hX.differentiable le_rfl V), real_inner_smul_left]
  ring

private theorem local_pair_eq (hn : ∀ V, 0 ≤ χ V) (F : Configuration N → ℝ)
    (A : Configuration N → Configuration N) (q : ℝ) (i : Fin N)
    (X : Configuration N → Velocity) (V : Configuration N) :
    ⟪localizedScore χ A V i,X V⟫_ℝ * localizedDensity χ F q V =
      (⟪F V • A V i,χ V • X V⟫_ℝ + ⟪F V • particleGradient χ i V,X V⟫_ℝ) / q := by
  rw [mul_comm, ← real_inner_smul_left, local_weighted_score hn]
  simp only [real_inner_smul_left,real_inner_smul_right,inner_add_left]
  ring

theorem HasWeakScore.localized (h : HasWeakScore F A) (hi : Integrable F)
    (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hn : ∀ V, 0 ≤ χ V) (q : ℝ) :
    HasWeakScore (localizedDensity χ F q) (localizedScore χ A) := by
  refine ⟨local_score_int h hi hc hk hn q, ?_⟩
  intro i X hX hXk
  have hd := hc.differentiable (by simp)
  have hg := compact_smul_right hi (contDiff_particleGradient hc i).continuous
    (compact_particleGradient hd hk i)
  have hY : ContDiff ℝ 1 (fun V => χ V • X V) := (hc.of_le (by simp)).smul hX
  have hYk : HasCompactSupport (fun V => χ V • X V) := hXk.smul_left (f := χ)
  have hb := compact_inner_right (h.integrable i) hY.continuous hYk
  have ht := compact_inner_right hg hX.continuous hXk
  have hdv := local_div_int hi hc hk i X hX
  have hw := h.weak i _ hY hYk
  have hd' (V : Configuration N) :
      particleDivergence X i V * localizedDensity χ F q V =
        (χ V * particleDivergence X i V) * F V / q := by
    rw [localizedDensity]
    ring
  have hb' (V : Configuration N) :
      ⟪A V i, χ V • X V⟫_ℝ * F V = ⟪F V • A V i, χ V • X V⟫_ℝ := by
    rw [real_inner_smul_left, mul_comm]
  simp only [local_div_eq (F := F) hd i X hX, hb', integral_add hdv ht] at hw
  simp only [hd', local_pair_eq hn F A q i X, integral_div, integral_add hb ht]
  rw [show (∫ V, (χ V * particleDivergence X i V) * F V) =
      -(∫ V, ⟪F V • A V i, χ V • X V⟫_ℝ) -
      (∫ V, ⟪F V • particleGradient χ i V,X V⟫_ℝ) from eq_sub_of_add_eq hw]
  ring

theorem collisionForm_radial_shift (V P : Configuration N) (d : ℝ) :
    collisionForm V (fun i => P i + d • V i) = collisionForm V P := by
  simp only [collisionForm, pairCost, coulomb_quadratic,
    show ∀ i j, P i + d • V i - (P j + d • V j) = P i - P j + d • (V i - V j)
      from fun _ _ => by module, map_add, map_smul, cross_self_eq_zero, smul_zero, add_zero]

theorem dissipationDensity_localized {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (F : Configuration N → ℝ) (A : Configuration N → Configuration N) (q : ℝ)
    (V : Configuration N) :
    dissipationDensity (localizedDensity (ψ ∘ energy) F q)
      (localizedScore (ψ ∘ energy) A) V =
    ψ (energy V) * dissipationDensity F A V / q := by
  have he : localizedScore (ψ ∘ energy) A V =
      fun i => A V i + ((ψ (energy V))⁻¹ * (2 * deriv ψ (energy V))) • V i := by
    funext i
    rw [localizedScore, particleGradient_comp_energy hψ, smul_smul, Function.comp_apply]
  rw [dissipationDensity, he, collisionForm_radial_shift, localizedDensity, Function.comp_apply,
    dissipationDensity]
  ring

end FengWangKac
