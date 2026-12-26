import FengWangKac.LandauDerivativeSpectral
import FengWangKac.RenyiGaussian

/-!
# Gaussian and frame estimates in the Bernstein argument

Continuity upgrades the Gaussian profile to pointwise inequalities.
These give the denominator bounds and control the reaction term. The
diffusion estimates follow from the anisotropic quadratic form bound.
-/

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {C c l L : ℝ}

theorem LandauAnisotropicBounds.frame_bounds (h : LandauAnisotropicBounds f C c)
    (v : Velocity) (σ : DiffusionFrame)
    (hσ : ∀ q, frameQuadratic σ q = landauQuadratic f v q) :
    (∀ p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ frameQuadratic σ p ∧
      frameQuadratic σ p ≤ C / bracket v * ‖p‖ ^ 2) ∧
    frameQuadratic σ v ≤ C / bracket v ^ 3 * ‖v‖ ^ 2 := by
  have hv := bracket_pos v
  have hC := h.upper_pos
  simp_rw [hσ]
  constructor
  · intro p
    constructor
    · rw [div_mul_eq_mul_div]
      exact h.isotropic_lower v p
    · apply (h.upper v p).trans
      have hs : ‖p‖ ^ 2 + ‖cross v p‖ ^ 2 ≤ bracket v ^ 2 * ‖p‖ ^ 2 := by
        rw [bracket_sq, cross_norm_sq]
        linarith only [sq_nonneg ⟪v, p⟫_ℝ]
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC.le)
        (by positivity)).trans_eq ?_
      field_simp
  · apply (h.upper v v).trans
    rw [cross_self_eq_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, div_mul_eq_mul_div]

private theorem everywhere_le {g : Velocity → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ x ∂volume, f x ≤ g x) (v : Velocity) : f v ≤ g v := by
  have hd := Measure.dense_of_ae h v
  rwa [(isClosed_le hf hg).closure_eq] at hd

theorem GaussianProfile.pointwise_bounds (h : GaussianProfile l L f)
    (hf : Continuous f) (v : Velocity) :
    l * exp (-L * ‖v‖ ^ 2) ≤ f v ∧ f v ≤ L * exp (-l * ‖v‖ ^ 2) := by
  have hg (a b : ℝ) : Continuous (fun v : Velocity => a * exp (-b * ‖v‖ ^ 2)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  exact ⟨everywhere_le (hg _ _) hf h.lower v, everywhere_le hf (hg _ _) h.upper v⟩

theorem GaussianProfile.bernstein_denominator (h : GaussianProfile l L f)
    (hl : 0 < l) (hL : 0 < L) (hf : Continuous f) (v : Velocity) :
    1 ≤ bernsteinY (1 + log L) f v ∧
    min 1 l * bracket v ^ 2 ≤ bernsteinY (1 + log L) f v ∧
    bernsteinY (1 + log L) f v ≤ (|1 + log L - log l| + L) * bracket v ^ 2 := by
  obtain ⟨hlo, hup⟩ := h.pointwise_bounds hf v
  have hu := Real.log_le_log (h.pos v) hup
  have hd := Real.log_le_log (show 0 < l * exp (-L * ‖v‖ ^ 2) by positivity) hlo
  rw [log_mul hL.ne' (exp_pos _).ne', log_exp] at hu
  rw [log_mul hl.ne' (exp_pos _).ne', log_exp] at hd
  rw [bernsteinY, bracket_sq]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hu, mul_nonneg hl.le (sq_nonneg ‖v‖)]
  · linarith only [hu, min_le_left (1 : ℝ) l,
      mul_le_mul_of_nonneg_right (min_le_right 1 l) (sq_nonneg ‖v‖)]
  · linarith only [hd, le_abs_self (1 + log L - log l), hL,
      mul_nonneg (abs_nonneg (1 + log L - log l)) (sq_nonneg ‖v‖)]

theorem GaussianProfile.bernstein_reaction_weight (h : GaussianProfile l L f)
    (hl : 0 < l) (hL : 0 < L) (hf : Continuous f) (v : Velocity) :
    f v * bracket v ^ 3 ≤ L * (exp (l / 2) / (l / 2)) ^ 2 := by
  have ha := half_pos hl
  have hb : bracket v ^ 2 ≤ exp (l / 2 * bracket v ^ 2) / (l / 2) := by
    rw [le_div_iff₀ ha]
    linarith only [add_one_le_exp (l / 2 * bracket v ^ 2)]
  have hv := bracket_pos v
  have hx : bracket v ^ 3 ≤ (exp (l / 2 * bracket v ^ 2) / (l / 2)) ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (sq_nonneg _) hb 2)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (bracket_ge_one v) (by decide)
  refine (mul_le_mul (h.pointwise_bounds hf v).2 hx (by positivity) (by positivity)).trans_eq ?_
  rw [div_pow, div_pow (exp (l / 2)), ← mul_div_assoc, ← mul_div_assoc, mul_assoc L,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← exp_add, bracket_sq]
  rw [show -l * ‖v‖ ^ 2 + ↑(2 : ℕ) * (l / 2 * (1 + ‖v‖ ^ 2)) = ↑(2 : ℕ) * (l / 2) by
    norm_num; ring]

end FengWangKac
