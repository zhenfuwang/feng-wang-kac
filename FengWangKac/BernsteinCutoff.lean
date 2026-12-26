import FengWangKac.BernsteinCutoffEstimate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Compact radial cutoff for the logarithmic gradient estimate

For inner radius R the profile is one throughout the closed ball of radius
R and vanishes outside the closed ball of radius 2R. Its weighted error is
uniform in R ≥ 1, so the estimate applies at any prescribed velocity.
-/

noncomputable section

open Real Set Metric
open scoped ContDiff

namespace FengWangKac

def bernsteinProfile (x : ℝ) := smoothTransition (2 - x)

theorem bernsteinProfile_smooth : ContDiff ℝ ∞ bernsteinProfile :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The squared smooth cutoff with inner radius R. -/
def bernsteinCutoff (R : ℝ) :=
  radialProfile (fun x => bernsteinProfile x ^ 2) (1 / R ^ 2)

theorem bernsteinCutoff_smooth (R : ℝ) : ContDiff ℝ ∞ (bernsteinCutoff R) :=
  radialProfile_smooth (bernsteinProfile_smooth.pow 2) _

theorem bernsteinCutoff_range (R : ℝ) (v : Velocity) :
    bernsteinCutoff R v ∈ Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  exact pow_le_one₀ (smoothTransition.nonneg _) (smoothTransition.le_one _)

theorem bernsteinCutoff_one {R : ℝ} (hR : 0 < R) {v : Velocity} (hv : ‖v‖ ≤ R) :
    bernsteinCutoff R v = 1 := by
  have he : 1 / R ^ 2 * ‖v‖ ^ 2 ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hv _
  simp only [bernsteinCutoff,radialProfile,bernsteinProfile,smoothTransition.one_of_one_le (show 1 ≤ 2 - 1 / R ^ 2 * ‖v‖ ^ 2 by linarith),one_pow]

private theorem argument_le {R : ℝ} {v : Velocity} (hv : bernsteinCutoff R v ≠ 0) :
    1 / R ^ 2 * ‖v‖ ^ 2 ≤ 2 := by
  by_contra! h
  apply hv
  simp only [bernsteinCutoff,radialProfile,bernsteinProfile,smoothTransition.zero_of_nonpos (show 2 - 1 / R ^ 2 * ‖v‖ ^ 2 ≤ 0 by linarith)]
  norm_num

theorem bernsteinCutoff_support {R : ℝ} (hR : 0 < R) :
    Function.support (bernsteinCutoff R) ⊆ closedBall 0 (2 * R) := by
  intro v hv
  have he := argument_le hv
  rw [div_mul_eq_mul_div, one_mul,div_le_iff₀ (by positivity)] at he
  rw [mem_closedBall, dist_zero_right]
  nlinarith [sq_nonneg R,norm_nonneg v]

theorem bernsteinCutoff_compact {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (bernsteinCutoff R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (bernsteinCutoff_support hR)

private theorem twice_of_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ (1 + 1) f := by
  exact h.of_le (WithTop.coe_le_coe.mpr (le_top (a := (1 + 1 : ℕ∞))))

private theorem bernsteinProfile_bounds : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc (0 : ℝ) 2,
    |deriv bernsteinProfile x| ≤ M ∧ |deriv (fun y => bernsteinProfile y ^ 2) x| ≤ M ∧
      |deriv (deriv (fun y => bernsteinProfile y ^ 2)) x| ≤ M := by
  have h₁ : ContDiff ℝ (1 + 1) bernsteinProfile := twice_of_smooth bernsteinProfile_smooth
  have h₂ : ContDiff ℝ (1 + 1) (fun y => bernsteinProfile y ^ 2) := h₁.pow 2
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 2)
    h₁.deriv'.continuous.continuousOn
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 2)
    h₂.deriv'.continuous.continuousOn
  obtain ⟨d,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 2)
    (h₂.deriv'.continuous_deriv le_rfl).continuousOn
  refine ⟨1 + |b| + |c| + |d|, by positivity, fun x hx => ?_⟩
  have h₃ := hb x hx
  have h₄ := hc x hx
  have h₅ := hd x hx
  simp only [Real.norm_eq_abs] at h₃ h₄ h₅
  refine ⟨h₃.trans ?_,h₄.trans ?_,h₅.trans ?_⟩ <;>
    linarith [le_abs_self b,le_abs_self c,le_abs_self d,
      abs_nonneg b,abs_nonneg c,abs_nonneg d]

/-- A single constant controls every radius and all admissible frozen
diffusion matrices and values of the Bernstein denominator. -/
theorem bernsteinCutoff_uniform {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 1 ≤ R → ∀ (v : Velocity) (σ : DiffusionFrame) (Y : ℝ),
      0 < bernsteinCutoff R v →
      (∀ p, frameQuadratic σ p ≤ C / bracket v * ‖p‖ ^ 2) →
      frameQuadratic σ v ≤ C / bracket v ^ 3 * ‖v‖ ^ 2 → Y ≤ B * bracket v ^ 2 →
      bracket v ^ 3 * (|frameLaplacian σ (bernsteinCutoff R) v| +
        (2 + 4 * Y) * frameQuadratic σ (gradient (bernsteinCutoff R) v) / bernsteinCutoff R v) ≤ D := by
  obtain ⟨M,hM,hbound⟩ := bernsteinProfile_bounds
  refine ⟨54 * M * C + 144 * (2 + 4 * B) * M ^ 2 * C, by positivity, ?_⟩
  intro R hR v σ Y hx hu hq hy
  have ha : 0 ≤ 1 / R ^ 2 := by positivity
  have ha' : 1 / R ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ hR
  have harg := argument_le hx.ne'
  have hr : 1 / R ^ 2 * bracket v ^ 2 ≤ 3 := by
    rw [bracket_sq,mul_add,mul_one]
    linarith
  obtain ⟨hd,he,hf⟩ := hbound _ ⟨mul_nonneg ha (sq_nonneg _),harg⟩
  exact bernstein_radial_estimate (twice_of_smooth bernsteinProfile_smooth) ha hC hB hM
    v σ Y hr hd he hf hx hu hq hy

/-- For each requested velocity, choose the inner radius large enough to
remove the cutoff at that point. The error constant is independent of it. -/
theorem exists_bernsteinCutoff {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ v₀ : Velocity, ∃ χ : Velocity → ℝ,
      ContDiff ℝ (1 + 1) χ ∧ HasCompactSupport χ ∧
      (∀ v, χ v ∈ Icc (0 : ℝ) 1) ∧ χ v₀ = 1 ∧
      ∀ (v : Velocity) (σ : DiffusionFrame) (Y : ℝ), 0 < χ v →
        (∀ p, frameQuadratic σ p ≤ C / bracket v * ‖p‖ ^ 2) →
        frameQuadratic σ v ≤ C / bracket v ^ 3 * ‖v‖ ^ 2 → Y ≤ B * bracket v ^ 2 →
        bracket v ^ 3 * (|frameLaplacian σ χ v| +
          (2 + 4 * Y) * frameQuadratic σ (gradient χ v) / χ v) ≤ D := by
  obtain ⟨D,hD,hbound⟩ := bernsteinCutoff_uniform hC hB
  refine ⟨D,hD,fun v₀ => ?_⟩
  let R := 1 + ‖v₀‖
  have hR : 0 < R := by unfold R; positivity
  exact ⟨bernsteinCutoff R,twice_of_smooth (bernsteinCutoff_smooth R),
    bernsteinCutoff_compact hR,bernsteinCutoff_range R,
    bernsteinCutoff_one hR (le_add_of_nonneg_left zero_le_one),
    hbound R (le_add_of_nonneg_right (norm_nonneg _))⟩

end FengWangKac
