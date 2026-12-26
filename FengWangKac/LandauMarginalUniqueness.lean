import FengWangKac.SuperadditivityMarginals

/-!
# Uniqueness from a common sequence of first marginals

At any fixed time the finite-time estimate for one particle vanishes
as the number of particles tends to infinity. A common sequence of
integrable particle densities therefore identifies two continuous
one-particle densities pointwise.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace FengWangKac

theorem marginalDensity_integrable {k n : ℕ} (hkn : k ≤ n)
    {F : Configuration n → ℝ} (hF : Integrable F) : Integrable (marginalDensity hkn F) := by
  let e : Fin k ⊕ Fin (n-k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))
  have hi := ((measurePreserving_joinBlocks e).integrable_comp_emb
    (joinBlocks e).measurableEmbedding).mpr hF
  exact hi.integral_prod_left

/-- Completing a square in the square root of the logarithm yields
an upper bound proportional to the inverse fourth root of the count. -/
theorem first_marginal_rate_tendsto_zero (K t : ℝ) :
    Tendsto (fun n : ℕ => 2 * √K * √((1 : ℝ) / n) * exp (K * t * √(log n) / 2))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ =>
      2 * √K * exp ((K*t)^2/4) * exp ((-1 / 4) * log n)) atTop (𝓝 0) := by
    have h := tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (by norm_num : (-1:ℝ)/4 < 0))
    simpa only [Function.comp_def, mul_zero] using h.const_mul (2 * √K * exp ((K*t)^2/4))
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : √((1:ℝ) / n) = exp (-log n / 2) := by
    rw [exp_half, exp_neg, exp_log (by positivity : 0 < (n:ℝ)), one_div]
  rw [he, mul_assoc, ← exp_add, mul_assoc (2 * √K), ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  linarith only [sq_nonneg (K*t - √(log n)), sq_sqrt (log_nonneg hn')]

private theorem first_marginal_triangle {n : ℕ} {f g : Velocity → ℝ}
    {F : Configuration n → ℝ} (hn : 1 ≤ n) (hf : Integrable f) (hg : Integrable g)
    (hF : Integrable F) :
    (∫ x : Configuration 1, |tensorDensity f x - tensorDensity g x|) ≤
      (∫ x, |marginalDensity hn F x - tensorDensity f x|) +
        ∫ x, |marginalDensity hn F x - tensorDensity g x| := by
  have hi := marginalDensity_integrable hn hF
  have jf := tensorDensity_integrable (N := 1) hf
  have jg := tensorDensity_integrable (N := 1) hg
  have i₁ : Integrable (fun x => |marginalDensity hn F x - tensorDensity f x|) := (hi.sub jf).abs
  have i₂ : Integrable (fun x => |marginalDensity hn F x - tensorDensity g x|) := (hi.sub jg).abs
  rw [← integral_add i₁ i₂]
  refine integral_mono (jf.sub jg).abs (i₁.add i₂) (fun x => ?_)
  simpa only [abs_sub_comm (tensorDensity f x) (marginalDensity hn F x)] using
    abs_sub_le (tensorDensity f x) (marginalDensity hn F x) (tensorDensity g x)

/-- The particle density at a given count can be any common approximation.
No consistency hypothesis between different counts is required. -/
theorem eq_of_common_first_marginals {f g : Velocity → ℝ}
    (cf : Continuous f) (cg : Continuous g) (hf : Integrable f) (hg : Integrable g)
    (K t : ℝ)
    (h : ∀ n : ℕ, ∀ hn : 1 ≤ n, ∃ F : Configuration n → ℝ, Integrable F ∧
      (∫ x, |marginalDensity hn F x - tensorDensity f x|) ≤
        2 * √K * √((1 : ℝ) / n) * exp (K * t * √(log n) / 2) ∧
      (∫ x, |marginalDensity hn F x - tensorDensity g x|) ≤
        2 * √K * √((1 : ℝ) / n) * exp (K * t * √(log n) / 2)) :
    f = g := by
  have hlim := first_marginal_rate_tendsto_zero K t
  have hle : (∫ x : Configuration 1, |tensorDensity f x - tensorDensity g x|) ≤ 0 := by
    rw [← zero_add (0:ℝ)]
    refine ge_of_tendsto (hlim.add hlim) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨F,hF,h₁,h₂⟩ := h n hn
    exact (first_marginal_triangle hn hf hg hF).trans (add_le_add h₁ h₂)
  have hi := ((tensorDensity_integrable (N := 1) hf).sub (tensorDensity_integrable hg)).abs
  have hz := (integral_eq_zero_iff_of_nonneg (fun x =>
      abs_nonneg (tensorDensity f x - tensorDensity g x)) hi).mp
    (hle.antisymm (integral_nonneg fun _ => abs_nonneg _))
  have he : tensorDensity (N := 1) f =ᵐ[volume] tensorDensity g := by
    filter_upwards [hz] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  have hcont {u : Velocity → ℝ} (hu : Continuous u) :
      Continuous (tensorDensity (N := 1) u) :=
    continuous_finset_prod _ fun i _ => hu.comp (continuous_apply i)
  funext v
  simpa [tensorDensity] using congrFun (Measure.eq_of_ae_eq he (hcont cf) (hcont cg)) (fun _ => v)

end FengWangKac
