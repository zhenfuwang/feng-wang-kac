import FengWangKac.FluxRadial

/-!
# Pointwise estimates on the small-velocity region

Lemma 4.6. The cutoff bound is applied to the vector field and to its
radial component separately. The radial estimate uses an extra velocity
moment of the integration variable and avoids an extra power of the
observation velocity.
-/

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {G H A K a : ℝ}

private theorem cutoff_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Velocity → E} {B L M R : ℝ} {v : Velocity}
    (hd : DifferentiableAt ℝ X v) (hB : ‖fderiv ℝ (fluxCutoff R) v‖ ≤ B)
    (hL : ‖X v‖ ≤ L) (hM : ‖fderiv ℝ X v‖ ≤ M * bracket v) :
    ‖fluxCutoff R v • X v‖ ≤ L ∧
    ‖fderiv ℝ (fun w => fluxCutoff R w • X w) v‖ ≤ (M + B * L) * bracket v := by
  have hc := fluxCutoff_le_one R v
  have hL' := (norm_nonneg _).trans hL
  have hB' := (norm_nonneg _).trans hB
  constructor
  · rw [norm_smul, Real.norm_of_nonneg (fluxCutoff_nonneg R v)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hL
  · rw [fderiv_fun_smul (fluxCutoff_diff R v) hd, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (fluxCutoff_nonneg R v)]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hM
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_mul hB hL (norm_nonneg _) hB').trans
        (le_mul_of_one_le_right (by positivity) (bracket_ge_one v))

private def fluxScale (G H K a : ℝ) := (3 * G + 5 * H) * K * fluxEnvelopeMass a

private def derivativeScale (G H K a B : ℝ) :=
  90 * H * K * fluxEnvelopeMass a + B * fluxScale G H K a

namespace FluxBounds

private theorem small_field (h : FluxBounds f G H) (hg : FluxWeight f K a)
    {R B : ℝ} (v : Velocity) (hB : ‖fderiv ℝ (fluxCutoff R) v‖ ≤ B) :
    ‖smallMeanFlux f R v‖ ≤ fluxScale G H K a ∧
    ‖fderiv ℝ (smallMeanFlux f R) v‖ ≤ derivativeScale G H K a B * bracket v := by
  rw [smallMeanFlux_eq]
  refine cutoff_field (h.weightedFlux_diff (hg.body R) v) hB (h.weighted_norm (hg.body R) v)
    (M := 90 * H * K * fluxEnvelopeMass a) ?_
  rw [mul_right_comm _ (fluxEnvelopeMass a)]
  exact h.weighted_derivative_norm (hg.body R) v

private theorem small_radial (h : FluxBounds f G H) (hg : FluxWeight f K (2 * a))
    {R B : ℝ} (v : Velocity) (hB : ‖fderiv ℝ (fluxCutoff R) v‖ ≤ B) :
    let L := K * (1 + 1 / a)
    |⟪v, smallMeanFlux f R v⟫_ℝ| ≤ fluxScale G H L a ∧
    ‖_root_.gradient (fun w => ⟪w, smallMeanFlux f R w⟫_ℝ) v‖ ≤
      derivativeScale G H L a B * bracket v := by
  have he : (fun w => ⟪w, smallMeanFlux f R w⟫_ℝ) =
      (fun w => fluxCutoff R w • radialFlux f (bodyWeight f R) w) := by
    funext w
    rw [smallMeanFlux_eq, real_inner_smul_right, smul_eq_mul, radialFlux]
  have hb := (hg.body R).reduced
  have hr := (hg.body R).radial
  dsimp only
  rw [← Real.norm_eq_abs, congrFun he v, _root_.gradient, LinearIsometryEquiv.norm_map, he]
  refine cutoff_field (h.radialFlux_diff hb v) hB (h.radialFlux_norm hb hr v)
    (M := 90 * H * (K * (1 + 1 / a)) * fluxEnvelopeMass a) ?_
  rw [mul_right_comm _ (fluxEnvelopeMass a)]
  exact h.radialFlux_derivative_norm hb hr v

private theorem small_defect (h : FluxBounds f G H) (hg : FluxWeight f K a)
    {R B : ℝ} (v : Velocity) (hB : ‖fderiv ℝ (fluxCutoff R) v‖ ≤ B) :
    |smallMeanDefect f R v| ≤
      (3 * derivativeScale G H K a B + G * fluxScale G H K a) * bracket v := by
  obtain ⟨h₀,h₁⟩ := h.small_field hg v hB
  unfold smallMeanDefect
  refine (abs_add_le _ _).trans ?_
  have hd := (velocityDivergence_le (h.smallMeanFlux_diff hg R v)).trans
    (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  have hi := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul h₀ (h.gradient v) (norm_nonneg _) ((norm_nonneg _).trans h₀))
  linarith only [hd, hi]

end FluxBounds

/-- Lemma 4.6 uniformly over all densities satisfying the bounds of
Proposition 1.6. Both conclusions hold with the same constant. -/
theorem small_velocity_pointwise (G H A α : ℝ) (hA : 0 ≤ A) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Velocity → ℝ, FluxBounds f G H →
    AEStronglyMeasurable f volume →
    (∀ᵐ w ∂volume, ‖f w‖ ≤ A * exp (-α * ‖w‖ ^ 2)) →
    ∀ R : ℝ, 0 < R → ∀ v : Velocity,
      ‖smallMeanFlux f R v‖ + |⟪v, smallMeanFlux f R v⟫_ℝ| ≤ C ∧
      ‖fderiv ℝ (smallMeanFlux f R) v‖ +
        ‖gradient (fun w => ⟪w, smallMeanFlux f R w⟫_ℝ) v‖ +
        |smallMeanDefect f R v| ≤ C * bracket v := by
  obtain ⟨B, _, hB⟩ := fluxCutoff_uniform
  let a := α / 3
  have ha : 0 < a := by unfold a; positivity
  let K := A * exp a / a
  let L := K * (1 + 1 / a)
  let C₀ := fluxScale G H K a + fluxScale G H L a
  let C₁ := derivativeScale G H K a B + derivativeScale G H L a B +
    (3 * derivativeScale G H K a B + G * fluxScale G H K a)
  let C := max 1 (max C₀ C₁)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun f h hm hf R hR v => ?_⟩
  have hg : FluxWeight f K (2 * a) := FluxWeight.of_gaussian hm hA ha (by
    rw [show 3 * a = α by unfold a; ring]
    exact hf)
  obtain ⟨h₀, h₁⟩ := h.small_field hg.reduced v (hB R hR v)
  obtain ⟨hr₀, hr₁⟩ := h.small_radial hg v (hB R hR v)
  constructor
  · exact (add_le_add h₀ hr₀).trans ((le_max_left C₀ C₁).trans (le_max_right 1 _))
  · refine (add_le_add (add_le_add h₁ hr₁) (h.small_defect hg.reduced v (hB R hR v))).trans ?_
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right ((le_max_right C₀ C₁).trans (le_max_right 1 _))
      (bracket_pos v).le

end FengWangKac
