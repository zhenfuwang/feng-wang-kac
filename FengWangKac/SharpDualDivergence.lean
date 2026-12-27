import FengWangKac.SharpDualEigen

/-! # The square of the divergence multiplier costs one inverse sample size -/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost

variable {n r : ℕ} {l L G H ε : ℝ} {f : Velocity → ℝ}

def divWeight (f : Velocity → ℝ) (V : Configuration n) :=
  ‖meanWeightedDiv f V‖ * (ell V)⁻¹ + 20 / n * ((ell V)⁻¹)^2

def divCost (l L G : ℝ) (r : ℕ) :=
  2 * (averageCost G (r*2) * eigenCost l L 2 (r*2) + 400 * eigenCost l L 4 r)

theorem divCost_pos (l L G : ℝ) (r : ℕ) : 0 < divCost l L G r := by
  have := copyCost_pos (r*2)
  have := eigenCost_pos l L 2 (r*2)
  have := eigenCost_pos l L 4 r
  unfold divCost averageCost
  positivity

theorem divWeight_measurable (h : FluxBounds f G H) :
    Measurable (divWeight (n := n) f) := by
  have hc : Continuous (meanWeightedDiv (N := n) f) :=
    continuous_const.smul (continuous_finset_sum _ fun i _ =>
      (continuous_weightedDiv h).comp (continuous_apply i))
  exact (hc.norm.measurable.mul measurable_ell.inv).add
    (measurable_const.mul (measurable_ell.inv.pow_const 2))

theorem divWeight_bound (f : Velocity → ℝ) (V : Configuration n) (hε : 0 ≤ ε)
    (he : 0 < ell V) (q : AffineMode) :
    |groupDivergence f ε V q| ≤ divWeight f V * ‖q‖ := by
  have hu := inv_anti₀ he (le_add_of_nonneg_left hε)
  refine (groupDivergence_bound f (V := V) (ε := ε) (by positivity) q).trans ?_
  refine mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (by positivity)

theorem divWeight_moment (hl : 0 < l) (hL : 0 < L) (hr : 0 < r)
    (hn : 8*(4*(r:ℝ)+4) ≤ n) (hf : GaussianProfile l L f)
    (h : FluxBounds f G H) (hd : Differentiable ℝ f) :
    Moment (law (hf.toPositiveDensity.law : Measure Velocity) n) r
      (fun V => divWeight f V ^ 2) (divCost l L G r / n) := by
  have hn' : 1 ≤ (n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hn₀ : 0 < n := by exact_mod_cast (zero_lt_one.trans_le hn')
  have hr' : 0 < r*2 := by omega
  have h₁ := mean_moment hn₀ hr' hf.toPositiveDensity h hd
  have h₂ := eigen_moment (n := n) hl hL (k := 2) (by decide) hr'
    (by push_cast; linarith) hf
  have h₃ := eigen_moment hl hL (k := 4) (by decide) hr (by simpa using hn) hf
  have h₄ := h₃.scale_left (sq_nonneg (20/(n:ℝ)))
  have h₅ := (((h₁.cauchy h₂).add h₄ hr).scale_left (show (0:ℝ) ≤ 2 by norm_num))
  refine (h₅.of_le ((divWeight_measurable h).pow_const 2).aemeasurable
    (ae_of_all _ fun _ => sq_nonneg _) ?_).enlarge ?_
  · filter_upwards with V
    unfold divWeight
    nlinarith only [sq_nonneg (‖meanWeightedDiv f V‖ * (ell V)⁻¹ -
      20 / n * ((ell V)⁻¹)^2)]
  · have h₆ : (20/(n:ℝ))^2 ≤ 400/n := by
      field_simp
      linarith
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right h₆ (eigenCost_pos _ _ _ _).le)) zero_le_two).trans_eq ?_
    unfold divCost
    ring

end FengWangKac.Sharp.DualFlux
