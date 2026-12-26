import FengWangKac.ShortPairLaplace
import FengWangKac.ShortPairBudget
import FengWangKac.ShortTailMoment
import FengWangKac.MomentGrowthGaussian

/-!
# Spatial smoothness and integrability of the short-time tests

Completing the square represents the heat average as a Laplace transform.
The quadratic bound on the logarithm suffices for all its derivatives at
positive heat times and for integrability against the high branch.
-/

noncomputable section
open MeasureTheory Real Filter
open scoped ContDiff InnerProductSpace

namespace FengWangKac.ShortPair

open ShortHeat

variable {N : ℕ} {s G L : ℝ} {f : Velocity → ℝ} {D : Configuration N → ℝ}

theorem kernel_moment (hs : 0 < s) : Integrable (fun z => bracket z ^ 2 * kernel s z) := by
  have h := MomentGrowth.gaussian_power 2 (gain s) (by positivity : 0 < 1 / (4*s))
  exact h.congr (ae_of_all _ fun z => by
    simp only [kernel,gain,show ∀ u : ℝ, -(1/(4*s))*u = -u/(4*s) from fun u => by ring])

theorem laplace_formula (f : Velocity → ℝ) (s : ℝ) (x : Velocity) :
    potential f s x = exp (-‖x‖^2 / (4*s)) *
      laplace (fun y => kernel s y * logDensity f y) ((1/(2*s)) • x) := by
  rw [potential,flow,laplace,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [smul_eq_mul,real_inner_smul_right,kernel,kernel,norm_sub_sq_real,real_inner_comm y x]
  rw [show -(‖x‖^2 - 2 * ⟪y,x⟫_ℝ + ‖y‖^2) / (4*s) =
      -‖x‖^2/(4*s) + (1/(2*s)) * ⟪y,x⟫_ℝ + -‖y‖^2/(4*s) by ring,exp_add,exp_add]
  ring

namespace Data

theorem log_moments (h : Data f G) (hs : 0 < s) :
    Moments (fun y => kernel s y * logDensity f y) := by
  have hc := (kernel_continuous s).mul h.diff.continuous
  refine ⟨hc,fun A => ?_⟩
  have hg := h.nonneg
  have hl := spread_pos
  refine ((kernel_moment (mul_pos zero_lt_two hs)).const_mul
    (spread * exp (2*s*A^2) * (|logDensity f 0| + 2*G))).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id.norm)).mul hc.norm).aestronglyMeasurable ?_
  filter_upwards with y
  have h₁ : exp (A*‖y‖) * kernel s y ≤ spread * exp (2*s*A^2) * kernel (2*s) y := by
    rw [kernel_split hs,← mul_assoc,mul_left_comm (exp _) spread,← exp_add]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ?_) spread_pos.le) (kernel_pos (by positivity) _).le
    field_simp
    linarith [sq_nonneg (4*s*A - ‖y‖)]
  rw [Real.norm_of_nonneg (by positivity),norm_mul,Real.norm_of_nonneg (kernel_pos hs _).le,← mul_assoc]
  refine (mul_le_mul h₁ (h.abs_log y) (norm_nonneg _)
    (mul_nonneg (by positivity) (kernel_pos (by positivity) _).le)).trans_eq ?_
  ring

theorem potential_smooth (h : Data f G) (hs : 0 < s) :
    ContDiff ℝ ∞ (potential f s) := by
  rw [show potential f s = _ from funext (laplace_formula f s)]
  exact ((contDiff_norm_sq ℝ).neg.div_const _).exp.mul
    ((h.log_moments hs).smooth.comp (contDiff_const.smul contDiff_id))

theorem test_smooth (h : Data f G) (hs : 0 < s) :
    ContDiff ℝ ∞ (test (N := N) f s) :=
  ContDiff.sum fun i _ => (h.potential_smooth hs).comp (contDiff_apply ℝ Velocity i)

theorem budget_le (h : Data f G) (hs : 0 < s) (x : Velocity) :
    budget f s x ≤ G ^ 2 := by
  refine (integral_mono (h.budget_int hs x)
    ((kernel_integrable_shift hs x).mul_const (G ^ 2)) ?_).trans_eq ?_
  · intro y
    have hy := bracket_pos y
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < bracket y ^ 4)).mpr ?_)
      (kernel_pos hs _).le
    refine (pow_le_pow_left₀ (norm_nonneg _) (h.bound y) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (bracket_ge_one _) (by decide)) (sq_nonneg _)
  · rw [integral_mul_const,kernel_shift hs,one_mul]

theorem potential_growth (h : Data f G) (hs : 0 < s) (x : Velocity) :
    ‖potential f s x‖ ≤ (2 * (|logDensity f 0| + 2*G) * (∫ z, bracket z ^ 2 * kernel s z))
      * bracket x ^ 2 := by
  have hg := h.nonneg
  rw [potential,flow_shift]
  refine (norm_integral_le_of_norm_le ((kernel_moment hs).const_mul
    (2 * (|logDensity f 0| + 2*G) * bracket x ^ 2)) ?_).trans_eq ?_
  · filter_upwards with z
    have hb : bracket (x-z)^2 ≤ 2 * bracket x^2 * bracket z^2 := by
      have hb := sum_sq (x-z) (-z)
      rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hb
      simp only [bracket_sq]
      linarith [mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖z‖)]
    rw [norm_mul,Real.norm_of_nonneg (kernel_pos hs z).le]
    refine (mul_le_mul_of_nonneg_left ((h.abs_log _).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))) (kernel_pos hs _).le).trans_eq ?_
    ring
  · rw [integral_const_mul]
    ring

theorem potential_int (h : Data f G) (hs : 0 < s) (hL : 0 < L)
    (hD : ShortTail.Dominated L D) (hi : Integrable D) (i : Fin N) :
    Integrable (fun V => potential f s (V i) * D V) := by
  have ht := (hD.moment hL hi (m := 2) (by decide) i).1
  refine (ht.const_mul (2 * (|logDensity f 0| + 2*G) *
    (∫ z, bracket z ^ 2 * kernel s z))).mono'
    (((h.potential_smooth hs).continuous.comp (continuous_apply i)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) ?_
  filter_upwards [hD] with V hv
  rw [norm_mul,Real.norm_of_nonneg hv.1,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.potential_growth hs _) hv.1

theorem test_int (h : Data f G) (hs : 0 < s) (hL : 0 < L)
    (hD : ShortTail.Dominated L D) (hi : Integrable D) :
    Integrable (fun V => test f s V * D V) := by
  simp only [test,Finset.sum_mul]
  exact integrable_finset_sum _ fun i _ => h.potential_int hs hL hD hi i

end Data
end FengWangKac.ShortPair
