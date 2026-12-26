import FengWangKac.FluxSplit

/-!
# The large-velocity pointwise estimate

Lemma 4.5 of Feng and Wang. The estimate is uniform in the truncation
radius and in all densities with the same Gaussian and logarithmic
derivative bounds. It applies in particular at the initial time.
-/

noncomputable section

open MeasureTheory Real Set
open scoped InnerProductSpace

namespace FengWangKac

variable {f g : Velocity → ℝ} {G H A K a : ℝ}

private def size (G H K a : ℝ) := (3 * G + 95 * H) * K * fluxEnvelopeMass a

namespace FluxBounds

private theorem size_nonneg (h : FluxBounds f G H) (hg : FluxWeight g K a) :
    0 ≤ size G H K a := by
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  have hK := hg.nonneg
  have hM := fluxEnvelopeMass_nonneg hg.pos
  unfold size
  positivity

private theorem field_estimates (h : FluxBounds f G H) (hg : FluxWeight g K a) (v : Velocity) :
    ‖weightedFlux f g v‖ ≤ size G H K a ∧
    ‖fderiv ℝ (weightedFlux f g) v‖ ≤ size G H K a * bracket v := by
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  have hK := hg.nonneg
  have hM := fluxEnvelopeMass_nonneg hg.pos
  have hv := bracket_pos v
  unfold size
  constructor
  · refine (h.weighted_norm hg v).trans ?_
    gcongr
    linarith
  · refine (h.weighted_derivative_norm hg v).trans ?_
    rw [mul_right_comm _ (bracket v)]
    gcongr
    linarith

private theorem largeMeanFlux_estimates (h : FluxBounds f G H) (hg : FluxWeight f K a)
    {R D : ℝ} (ht : FluxWeight (tailWeight f R) D a) (v : Velocity) :
    let L := size G H D a +
      (1 - fluxCutoff R v + ‖fderiv ℝ (fluxCutoff R) v‖) * size G H K a
    ‖largeMeanFlux f R v‖ ≤ L ∧ ‖fderiv ℝ (largeMeanFlux f R) v‖ ≤ L * bracket v := by
  have hc := sub_nonneg.mpr (fluxCutoff_le_one R v)
  have hs := h.size_nonneg hg
  have hc' : DifferentiableAt ℝ (fun w => 1 - fluxCutoff R w) v :=
    (fluxCutoff_diff R v).const_sub _
  have hb := h.weightedFlux_diff (hg.body R) v
  have htail := h.weightedFlux_diff ht v
  obtain ⟨ht₀, ht₁⟩ := h.field_estimates ht v
  obtain ⟨hb₀, hb₁⟩ := h.field_estimates (hg.body R) v
  dsimp only
  rw [h.largeMeanFlux_eq hg]
  constructor
  · refine (norm_add_le _ _).trans (add_le_add ht₀ ?_)
    rw [norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) hb₀ (norm_nonneg _) (by positivity)
  · have hbody : DifferentiableAt ℝ
        (fun w => (1 - fluxCutoff R w) • weightedFlux f (bodyWeight f R) w) v :=
      hc'.smul hb
    rw [fderiv_fun_add htail hbody, fderiv_fun_smul hc' hb,
      fderiv_const_sub, add_mul, add_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ht₁ ?_)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hb₁ hc
    · rw [ContinuousLinearMap.norm_smulRight_apply, norm_neg]
      exact (mul_le_mul_of_nonneg_left hb₀ (norm_nonneg _)).trans
        (le_mul_of_one_le_right (by positivity) (bracket_ge_one v))

private theorem defect_estimate (h : FluxBounds f G H) (hg : FluxWeight f K a)
    {R D : ℝ} (ht : FluxWeight (tailWeight f R) D a) (v : Velocity) :
    |largeMeanDefect f R v| ≤ (3 + G) * (size G H D a +
      (1 - fluxCutoff R v + ‖fderiv ℝ (fluxCutoff R) v‖) * size G H K a) * bracket v := by
  obtain ⟨h₀, h₁⟩ := h.largeMeanFlux_estimates hg ht v
  unfold largeMeanDefect
  refine (abs_add_le _ _).trans ?_
  have hd := (velocityDivergence_le (h.largeMeanFlux_diff hg R v)).trans
    (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  have hi := (abs_real_inner_le_norm _ _).trans (mul_le_mul h₀ (h.gradient v)
    (norm_nonneg _) ((norm_nonneg _).trans h₀))
  linarith only [hd, hi]

private theorem defect_outer (h : FluxBounds f G H) (hg : FluxWeight f K a)
    {R B : ℝ} (v : Velocity) (hB : ‖fderiv ℝ (fluxCutoff R) v‖ ≤ B) :
    |largeMeanDefect f R v| ≤
      (3 + G) * ((2 + B) * size G H K a) * bracket v := by
  have hG := h.gradient_nonneg
  have hs := h.size_nonneg hg
  have hv := bracket_pos v
  refine (h.defect_estimate hg (hg.tail R) v).trans ?_
  apply mul_le_mul_of_nonneg_right _ hv.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right
    (show 1 - fluxCutoff R v + ‖fderiv ℝ (fluxCutoff R) v‖ ≤ 1 + B by
      linarith [fluxCutoff_nonneg R v]) hs]

private theorem absorb_bracket {v : Velocity} {R : ℝ} (ha : 0 < a) (hv : bracket v ≤ R) :
    exp (-a * R ^ 2) * bracket v ≤ 2 / a * exp (-(a / 2) * R ^ 2) := by
  have hR := (bracket_ge_one v).trans hv
  have h : bracket v ≤ 2 / a * exp (a / 2 * R ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    have h₁ : bracket v ≤ R ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h₁ ha.le, add_one_le_exp (a / 2 * R ^ 2)]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

private theorem defect_inner (h : FluxBounds f G H) (hg : FluxWeight f K (2 * a))
    {R : ℝ} (hR : 0 < R) {v : Velocity} (hv : bracket v ≤ R) :
    |largeMeanDefect f R v| ≤
      (3 + G) * size G H K a * exp a * (2 / a) * exp (-(a / 2) * R ^ 2) := by
  have hG := h.gradient_nonneg
  have hs := h.size_nonneg hg.reduced
  refine (h.defect_estimate hg.reduced (hg.tail_gaussian hR) v).trans ?_
  rw [fluxCutoff_one hv, fluxCutoff_derivative_zero hv, norm_zero, sub_self, add_zero,
    zero_mul, add_zero]
  calc
    _ = (3 + G) * size G H K a * exp a * (exp (-a * R ^ 2) * bracket v) := by
      unfold size
      ring
    _ ≤ _ := by
      rw [mul_assoc _ (2 / a)]
      exact mul_le_mul_of_nonneg_left (absorb_bracket hg.reduced.pos hv) (by positivity)

end FluxBounds

/-- Lemma 4.5. The constants are chosen before the density, the radius, and
the point, so the same estimate holds at all times with common input bounds. -/
theorem large_velocity_pointwise (G H A α : ℝ) (hA : 0 ≤ A) (hα : 0 < α) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : Velocity → ℝ, FluxBounds f G H →
    AEStronglyMeasurable f volume →
    (∀ᵐ w ∂volume, ‖f w‖ ≤ A * exp (-α * ‖w‖ ^ 2)) →
    ∀ R : ℝ, 0 < R → ∀ v : Velocity, |largeMeanDefect f R v| ≤
      C * (if R < bracket v then bracket v else 0) + C * exp (-c * R ^ 2) := by
  obtain ⟨B, _, hB⟩ := fluxCutoff_uniform
  let a := α / 3
  have ha : 0 < a := by unfold a; positivity
  let K := A * exp a / a
  let D := size G H K a
  let L := (3 + G) * ((2 + B) * D)
  let M := (3 + G) * D * exp a * (2 / a)
  let C := max 1 (max L M)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, a / 2, hC, by positivity, fun f h hm hf R hR v => ?_⟩
  have hg : FluxWeight f K (2 * a) := FluxWeight.of_gaussian hm hA ha (by
    rw [show 3 * a = α by unfold a; ring]
    exact hf)
  split_ifs with hv
  · refine (h.defect_outer hg.reduced v (hB R hR v)).trans (le_add_of_le_of_nonneg ?_
      (by positivity))
    exact mul_le_mul_of_nonneg_right ((le_max_left L M).trans (le_max_right 1 _))
      (bracket_pos v).le
  · rw [mul_zero, zero_add]
    exact (h.defect_inner hg hR (le_of_not_gt hv)).trans (mul_le_mul_of_nonneg_right
      ((le_max_right L M).trans (le_max_right 1 _)) (exp_pos _).le)

/-- Specialization to the exact Gaussian convention in Assumption 1.2. -/
theorem initial_large_velocity_pointwise (b : InitialBounds) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : Velocity → ℝ, InitialDensity b f →
    ∀ R : ℝ, 0 < R → ∀ v : Velocity, |largeMeanDefect f R v| ≤
      C * (if R < bracket v then bracket v else 0) + C * exp (-c * R ^ 2) := by
  obtain ⟨C, c, hC, hc, h⟩ := large_velocity_pointwise b.L₁ b.L₂ b.L₀ b.L₀⁻¹
    b.gaussian_pos.le (inv_pos.mpr b.gaussian_pos)
  refine ⟨C, c, hC, hc, fun f hf =>
    h f hf.fluxBounds hf.continuous.aestronglyMeasurable (ae_of_all _ fun w => ?_)⟩
  rw [Real.norm_of_nonneg (hf.nonneg w), neg_mul, ← div_eq_inv_mul, ← neg_div]
  exact hf.gaussian w

end FengWangKac
