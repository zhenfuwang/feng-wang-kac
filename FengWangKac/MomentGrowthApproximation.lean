import FengWangKac.MomentGrowthCutoff

/-!
# Uniform approximation on a finite time interval

A single Gaussian envelope on the interval gives the cutoff estimate.
Its constants are multiplied by the cutoff scale, so they disappear
from the final linear growth rate.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac.MomentGrowth

open WeakTimeMass

variable {K a B : ℝ}

def approx (n : ℕ) (r : ℝ) (v : Velocity) := power (n+4) v * massCutoff r v

theorem approx_smooth (n : ℕ) (r : ℝ) : ContDiff ℝ ∞ (approx n r) :=
  (power_smooth _).mul (cutoff_smooth _)

theorem approx_compact (n : ℕ) {r : ℝ} (hr : 0 < r) : HasCompactSupport (approx n r) :=
  (massCutoff_compact hr).mul_left

theorem approximation (n : ℕ) (hK : 0 ≤ K) (hB : 0 ≤ B) (ha : 0 < a) :
    ∃ M ≥ (0:ℝ), ∀ f : Velocity → ℝ, Data n K f → FluxWeight f B a →
      ∀ σ : Velocity → DiffusionFrame,
        (∀ v p, frameQuadratic (σ v) p = landauQuadratic f v p) →
        ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ v,
          |action f (approx n r) σ v - action f (power (n+4)) σ v| ≤
            M * r * bracket v ^ (n+4) := by
  obtain ⟨P,hP,hp⟩ := WeakTimeMass.action_bound (fluxCutoff_smooth 2) baseCutoff_compact hB ha
  obtain ⟨Q,hQ,hq⟩ := cutoff_gradient
  have hS := size_nonneg hK
  refine ⟨P + ((n:ℝ)+4) * ((n:ℝ)+8) * size K + 4 * ((n:ℝ)+4) * Q * size K,
    by positivity,?_⟩
  intro f hf hw σ hσ r hr hr' v
  have hv := bracket_pos v
  have he : |action f (massCutoff r) σ v| ≤ P * r := by
    rw [← Real.norm_eq_abs]
    exact hp f hw v _ (hσ v) r hr hr'
  have h₁ := mul_le_mul_of_nonneg_left he (pow_pos hv (n+4)).le
  have h₂ := mul_le_mul (cutoff_diff hr v) (hf.action_abs v (hσ v)) (abs_nonneg _) (by positivity)
  have h₃ := (mixed_bound n (gradient (massCutoff r) v) v (σ v)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hq r hr v) (by positivity))
      (hf.trace_bound v _ (hσ v)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one v)
    (by omega : n+3 ≤ n+4)) (by positivity : 0 ≤ ((n:ℝ)+4) * Q * r * (2 * size K))
  have hg : action f (approx n r) σ v - action f (power (n+4)) σ v =
      power (n+4) v * action f (massCutoff r) σ v +
      (massCutoff r v - 1) * action f (power (n+4)) σ v +
      2 * frameBilinear (σ v) (gradient (power (n+4)) v) (gradient (massCutoff r) v) := by
    unfold approx
    rw [action_product (power_smooth _) (cutoff_smooth _)]
    ring
  rw [hg]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul (massCutoff r v - 1),abs_mul 2,abs_of_nonneg (zero_le_two : (0:ℝ) ≤ 2),
    power,abs_of_nonneg (pow_pos hv (n+4)).le]
  refine (add_le_add (add_le_add h₁ h₂) (mul_le_mul_of_nonneg_left h₃ zero_le_two)).trans ?_
  simp only [pow_succ (bracket v) (n+3)] at h₄ ⊢
  linarith only [h₄]

end FengWangKac.MomentGrowth
