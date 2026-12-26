import FengWangKac.TruncatedGroundStateEntropy
import FengWangKac.ContinuumBasic
import FengWangKac.FluxCutoff

/-!
# Localizing the square root of the density ratio

A cutoff in the Japanese bracket gives two errors. The lost mass and
the new gradient terms are bounded by a moment of the original density.
On the cutoff support the desired inverse cubic weight costs at most
the cube of the radius.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac.TruncatedGroundState
open GroundState

variable {f : Velocity → ℝ} {R B : ℝ} {k : ℕ}

def localized (R : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  fluxCutoff R v * groundState f v

def weightedFisher (f : Velocity → ℝ) (v : Velocity) :=
  ‖maxwellianScore f v‖ ^ 2 / bracket v ^ 3 * f v

theorem weightedFisher_nonneg (h : PositiveDensity f) (v) : 0 ≤ weightedFisher f v :=
  mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (bracket_pos v).le _)) (h.pos v).le

theorem localized_smooth (h : PositiveDensity f) (hc : ContDiff ℝ 1 f) (R : ℝ) :
    ContDiff ℝ 1 (localized R f) :=
  ((fluxCutoff_smooth R).of_le (by simp)).mul (smooth hc h.pos)

theorem localized_nonneg (h : PositiveDensity f) (R : ℝ) (v : Velocity) :
    0 ≤ localized R f v := mul_nonneg (fluxCutoff_nonneg _ _) (pos h.pos v).le

theorem localized_square (h : PositiveDensity f) (R : ℝ) (v : Velocity) :
    localized R f v ^ 2 * maxwellian v ≤ f v := by
  rw [localized, mul_pow, mul_assoc, square h.pos]
  exact mul_le_of_le_one_left (h.pos v).le
    (pow_le_one₀ (fluxCutoff_nonneg _ _) (fluxCutoff_le_one _ _))

private theorem tail (hk : 2 ≤ k) (hR : 0 < R) (h : PositiveDensity f)
    {v : Velocity} (hv : R ≤ bracket v) :
    bracket v ^ 2 * f v ≤ (1 / R ^ (k-2)) * (bracket v ^ k * f v) := by
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h.pos v).le
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hv (k-2)) (sq_nonneg _)).trans_eq ?_
  rw [← pow_add, Nat.add_sub_of_le hk]

theorem deficit_bound (hk : 2 ≤ k) (hR : 0 < R) (h : PositiveDensity f) (v : Velocity) :
    f v - localized R f v ^ 2 * maxwellian v ≤
      (1 / R ^ (k-2)) * (bracket v ^ k * f v) := by
  have hp := h.pos v
  have hb := bracket_pos v
  rcases le_total (bracket v) R with hv | hv
  · rw [localized, fluxCutoff_one hv, one_mul, square h.pos, sub_self]
    positivity
  · refine le_trans ?_ (tail hk hR h hv)
    exact (sub_le_self _ (mul_nonneg (sq_nonneg _) (maxwellian_pos v).le)).trans
      (le_mul_of_one_le_left hp.le (one_le_pow₀ (bracket_ge_one v)))

theorem deviation_bound (hk : 2 ≤ k) (hR : 0 < R) (h : PositiveDensity f) (v : Velocity) :
    bracket v ^ 2 * deviation (groundState f) v ≤
      bracket v ^ 2 * deviation (localized R f) v +
      (1 / R ^ (k-2)) * (bracket v ^ k * f v) := by
  have hp := h.pos v
  have hb := bracket_pos v
  rcases le_total (bracket v) R with hv | hv
  · simp only [deviation, localized, fluxCutoff_one hv, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ (add_le_add le_rfl (tail hk hR h hv))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [deviation, deviation, ← square h.pos v, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (maxwellian_pos _).le
  have hm : localized R f v ≤ groundState f v :=
    mul_le_of_le_one_left (pos h.pos _).le (fluxCutoff_le_one _ _)
  nlinarith only [hm, sq_nonneg (localized R f v)]

private theorem cutoff_gradient (hk : 2 ≤ k) (hR : 0 < R) (h : PositiveDensity f)
    (hb : ∀ v, ‖fderiv ℝ (fluxCutoff R) v‖ ≤ B) (v : Velocity) :
    ‖gradient (fluxCutoff R) v‖ ^ 2 * f v ≤
      B ^ 2 * ((1 / R ^ (k-2)) * (bracket v ^ k * f v)) := by
  have hp := h.pos v
  have hv := bracket_pos v
  rw [gradient, LinearIsometryEquiv.norm_map]
  rcases le_total (bracket v) R with he | he
  · rw [fluxCutoff_derivative_zero he, norm_zero, zero_pow (by decide : 2 ≠ (0:ℕ)), zero_mul]
    positivity
  · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hb v) _)
      ((le_mul_of_one_le_left hp.le (one_le_pow₀ (bracket_ge_one v))).trans (tail hk hR h he))
      hp.le (sq_nonneg _)

private theorem cutoff_fisher (hR : 0 < R) (h : PositiveDensity f) (hc : ContDiff ℝ 1 f)
    (v : Velocity) :
    fluxCutoff R v ^ 2 * dirichlet (groundState f) v ≤
      2 * R ^ 3 * weightedFisher f v := by
  have hn := weightedFisher_nonneg h v
  have hv := bracket_pos v
  have he : dirichlet (groundState f) v = bracket v ^ 3 / 4 * weightedFisher f v := by
    rw [fisher_eq hc h.pos, weightedFisher, maxwellianScore]
    field_simp
  rcases le_total (2 * R) (bracket v) with hb | hb
  · rw [fluxCutoff_zero hR hb, zero_pow (by decide : 2 ≠ (0:ℕ)), zero_mul]
    positivity
  · refine (mul_le_of_le_one_left (dirichlet_nonneg _ _)
      (pow_le_one₀ (fluxCutoff_nonneg _ _) (fluxCutoff_le_one _ _))).trans ?_
    rw [he]
    refine mul_le_mul_of_nonneg_right ?_ hn
    linarith only [pow_le_pow_left₀ hv.le hb 3]

theorem dirichlet_bound (hk : 2 ≤ k) (hR : 0 < R) (h : PositiveDensity f)
    (hc : ContDiff ℝ 1 f) (hb : ∀ v, ‖fderiv ℝ (fluxCutoff R) v‖ ≤ B) (v : Velocity) :
    dirichlet (localized R f) v ≤ 4 * R ^ 3 * weightedFisher f v +
      2 * B ^ 2 * ((1 / R ^ (k-2)) * (bracket v ^ k * f v)) := by
  have H (x y : Velocity) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans ?_
    nlinarith only [sq_nonneg (‖x‖ - ‖y‖)]
  have h₁ := cutoff_gradient hk hR h hb v
  have h₂ := cutoff_fisher hR h hc v
  unfold dirichlet at h₂ ⊢
  unfold localized
  rw [velocity_gradient_mul (fluxCutoff_diff R v) ((smooth hc h.pos).differentiable le_rfl v)]
  refine (mul_le_mul_of_nonneg_right (H _ _) (maxwellian_pos v).le).trans ?_
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have he := congrArg (fun a => ‖gradient (fluxCutoff R) v‖ ^ 2 * a) (square h.pos v)
  dsimp only at he
  linarith only [h₁, h₂, he]

end FengWangKac.TruncatedGroundState
