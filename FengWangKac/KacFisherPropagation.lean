import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A great-circle estimate for angular Fisher dissipation

On a great circle a particle exchange sends the angular variable to its antipode.
For exchangeable densities the square root of the restricted density therefore
has period π. Averaging the mean-square increments of its derivative over
shifts in [-π/2, π/2] gives a Poincaré constant sufficient for the Coulomb
exponent. A total derivative then converts the estimate to log derivatives.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.KacFisherPropagation

private theorem derivative_periodic {f g : ℝ → ℝ} (hp : Function.Periodic f π)
    (hd : ∀ t, HasDerivAt f (g t) t) : Function.Periodic g π := by
  intro t
  have h := (hd (t + π)).comp t ((hasDerivAt_id' t).add_const π)
  have he : f ∘ (fun t => t + π) = f := funext hp
  rw [he, mul_one] at h
  exact h.unique (hd t)

private theorem shift_integral {f : ℝ → ℝ} (hc : Continuous f)
    (hp : Function.Periodic f π) (a : ℝ) :
    (∫ t in a..a + π, f t) = ∫ t in 0..π, f t := by
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a (a + π))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 π) (hc.intervalIntegrable π (a + π))
  have h₃ := intervalIntegral.integral_comp_add_right (a := 0) (b := a) f π
  simp_rw [hp _, zero_add] at h₃
  linarith only [h₁, h₂, h₃]

private theorem rectangle {f : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry f))
    (a b c d : ℝ) :
    Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  rw [Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem avg_sq {f : ℝ → ℝ} (hc : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 := by
  let m := ∫ t in (0 : ℝ)..1, f t
  have h₁ := continuous_const (y := 2 * m) |>.mul hc
  have h₂ := (hc.pow 2).add (continuous_const (y := m ^ 2))
  have h := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one' ℝ) (h₁.intervalIntegrable 0 1)
    (h₂.intervalIntegrable 0 1) (fun t _ => by nlinarith only [sq_nonneg (f t - m)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((hc.pow 2).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at h
  unfold m at h
  linarith only [h]

private theorem shift_cost {f g : ℝ → ℝ} (hp : Function.Periodic f π)
    (hd : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g) (s : ℝ) :
    (∫ t in (0 : ℝ)..π, (f (t+s) - f t) ^ 2) ≤
      s ^ 2 * ∫ t in (0 : ℝ)..π, g t ^ 2 := by
  have hc₁ : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let H (t u : ℝ) := (g (t + u * s) * s) ^ 2
  have hH : Continuous (Function.uncurry H) := by unfold Function.uncurry H; fun_prop
  have hi := rectangle hH 0 π 0 1
  have hpt (t : ℝ) : (f (t+s) - f t) ^ 2 ≤ ∫ u in Ioc (0 : ℝ) 1, H t u := by
    have hg : Continuous (fun u => g (t + u * s) * s) := by fun_prop
    have hh (u : ℝ) : HasDerivAt (fun x => f (t + x * s)) (g (t + u * s) * s) u := by
      simpa only [one_mul] using (hd (t + u * s)).comp u
        (((hasDerivAt_id' u).mul_const s).const_add t)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hh u)
      (hg.intervalIntegrable 0 1)
    have h := avg_sq hg
    rw [he, one_mul, zero_mul, add_zero, intervalIntegral.integral_of_le zero_le_one] at h
    exact h
  have hcont : Continuous (fun t => (f (t+s) - f t) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  refine (integral_mono hcont.integrableOn_Ioc hi.integral_prod_left hpt).trans_eq ?_
  change (∫ t in Ioc 0 π, ∫ u in Ioc 0 1, H t u) = _
  rw [integral_integral_swap hi]
  have hp₂ : Function.Periodic (fun t => g t ^ 2) π :=
    fun t => congrArg (· ^ 2) (derivative_periodic hp hd t)
  have hu (u : ℝ) : (∫ t in Ioc 0 π, H t u) = (∫ t in (0 : ℝ)..π, g t ^ 2) * s ^ 2 := by
    simp only [H, mul_pow, integral_mul_const]
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_comp_add_right (fun t => g t ^ 2), zero_add, add_comm π,
      shift_integral (hc.pow 2) hp₂]
  simp_rw [hu]
  rw [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left zero_le_one,
    smul_eq_mul, one_mul, mul_comm]

private theorem mean_shift_cost {f : ℝ → ℝ} (hp : Function.Periodic f π)
    (hc : Continuous f) (hm : (∫ t in (0 : ℝ)..π, f t) = 0) :
    (∫ s in -(π / 2)..π / 2, ∫ t in (0 : ℝ)..π, (f (t+s) - f t) ^ 2) =
      2 * π * ∫ t in (0 : ℝ)..π, f t ^ 2 := by
  let H (s t : ℝ) := (f (t+s) - f t) ^ 2
  have hH : Continuous (Function.uncurry H) := by unfold Function.uncurry H; fun_prop
  have hπ : -(π / 2) ≤ π / 2 := by linarith only [Real.pi_pos]
  have hi := rectangle hH (-(π / 2)) (π / 2) 0 π
  have ht (t : ℝ) :
      (∫ s in Ioc (-(π / 2)) (π / 2), H s t) =
        (∫ t in (0 : ℝ)..π, f t ^ 2) + π * f t ^ 2 := by
    rw [← intervalIntegral.integral_of_le hπ]
    have hs : Continuous (fun s => f (t+s)) := by fun_prop
    have he : t + π / 2 = t + -(π / 2) + π := by ring
    have hp₂ : Function.Periodic (fun t => f t ^ 2) π := fun t => congrArg (· ^ 2) (hp t)
    simp only [H, sub_sq]
    rw [intervalIntegral.integral_add
      (((hs.pow 2).sub ((continuous_const.mul hs).mul continuous_const)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_sub ((hs.pow 2).intervalIntegrable _ _)
      (((continuous_const.mul hs).mul continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (fun t => f t ^ 2),
      intervalIntegral.integral_comp_add_left f, he,
      shift_integral hc hp, shift_integral (hc.pow 2) hp₂, hm, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  simp_rw [intervalIntegral.integral_of_le hπ, intervalIntegral.integral_of_le Real.pi_pos.le]
  change (∫ s in Ioc (-(π / 2)) (π / 2), ∫ t in Ioc 0 π, H s t) = _
  rw [integral_integral_swap hi]
  simp_rw [ht, intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [integral_add continuous_const.integrableOn_Ioc
    ((hc.pow 2).integrableOn_Ioc.integrable.const_mul _), setIntegral_const,
    volume_real_Ioc, sub_zero, max_eq_left Real.pi_pos.le, smul_eq_mul, integral_const_mul]
  ring

/-- The shift argument for a zero-mean derivative on a circle of length π. -/
theorem periodic_poincare {f g : ℝ → ℝ} (hp : Function.Periodic f π)
    (hd : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g)
    (hm : (∫ t in (0 : ℝ)..π, f t) = 0) :
    24 * (∫ t in (0 : ℝ)..π, f t ^ 2) ≤ π ^ 2 * ∫ t in (0 : ℝ)..π, g t ^ 2 := by
  have hc₁ : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let H (s t : ℝ) := (f (t+s) - f t) ^ 2
  have hH : Continuous (Function.uncurry H) := by unfold Function.uncurry H; fun_prop
  have hπ : -(π / 2) ≤ π / 2 := by linarith only [Real.pi_pos]
  have hi := rectangle hH (-(π / 2)) (π / 2) 0 π
  have hcont : Continuous (fun s : ℝ => s ^ 2 * ∫ t in (0 : ℝ)..π, g t ^ 2) := by fun_prop
  have hpt (s : ℝ) : (∫ t in Ioc 0 π, H s t) ≤ s ^ 2 * ∫ t in (0 : ℝ)..π, g t ^ 2 := by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    exact shift_cost hp hd hc s
  have h := integral_mono hi.integral_prod_left hcont.integrableOn_Ioc hpt
  change (∫ s in Ioc (-(π / 2)) (π / 2), ∫ t in Ioc 0 π, (f (t+s) - f t) ^ 2) ≤ _ at h
  simp_rw [← intervalIntegral.integral_of_le hπ, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    at h
  rw [mean_shift_cost hp hc₁ hm, intervalIntegral.integral_mul_const, integral_pow] at h
  norm_num at h
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [h]

private theorem pi_sq_bound : 9 * π ^ 2 ≤ 96 := by
  have hπ := Real.pi_le_four
  have hs := Real.sin_gt_sub_cube (x := π / 6) (by positivity) (by linarith only [hπ])
  rw [Real.sin_pi_div_six] at hs
  have hπ' : π < 13 / 4 := by
    by_contra! hh
    have h : 0 ≤ 144 - (π ^ 2 + π * (13 / 4) + (13 / 4 : ℝ) ^ 2) := by
      nlinarith only [hπ, Real.pi_pos]
    linarith only [hs, mul_nonneg (sub_nonneg.mpr hh) h]
  nlinarith only [hπ', Real.pi_pos]

/-- Angular Fisher dissipation along a great circle. Here `h` is the logarithm of
the density restricted to the circle and `p`, `q` its first and second derivatives.
The constant `9/4` absorbs the square of half the Coulomb exponent. -/
theorem great_circle_log_hessian {h p q : ℝ → ℝ} (hp : Function.Periodic h π)
    (hd : ∀ t, HasDerivAt h (p t) t) (hd' : ∀ t, HasDerivAt p (q t) t)
    (hc : Continuous q) :
    (9 / 4 : ℝ) * (∫ t in (0 : ℝ)..π, exp (h t) * p t ^ 2) ≤
      ∫ t in (0 : ℝ)..π, exp (h t) * q t ^ 2 := by
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hd' t).continuousAt
  have hpp := derivative_periodic hp hd
  let g (t : ℝ) := exp (h t / 2)
  let f (t : ℝ) := g t * p t / 2
  let b (t : ℝ) := g t * (q t / 2 + p t ^ 2 / 4)
  have hgp : Function.Periodic g π := fun t => by simp only [g, hp t]
  have hgd (t : ℝ) : HasDerivAt g (f t) t := by
    convert ((hd t).div_const 2).exp using 1
    dsimp [f, g]
    ring
  have hfd (t : ℝ) : HasDerivAt f (b t) t := by
    convert ((hgd t).mul (hd' t)).div_const 2 using 1
    dsimp [f, b]
    ring
  have hgc : Continuous g := by unfold g; fun_prop
  have hfc : Continuous f := by unfold f; fun_prop
  have hbc : Continuous b := by unfold b; fun_prop
  have hfm : (∫ t in (0 : ℝ)..π, f t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgd t)
      (hfc.intervalIntegrable _ _)]
    exact sub_eq_zero.mpr (by simpa only [zero_add] using hgp 0)
  -- Applying Poincaré to the derivative of the square root controls the first derivative.
  have hpo := periodic_poincare (derivative_periodic hgp hgd) hfd hbc hfm
  have hbi : 0 ≤ ∫ t in (0 : ℝ)..π, b t ^ 2 := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hbound : 9 * (∫ t in (0 : ℝ)..π, f t ^ 2) ≤ 4 * ∫ t in (0 : ℝ)..π, b t ^ 2 :=
    by linarith only [hpo, mul_le_mul_of_nonneg_right pi_sq_bound hbi]
  -- The extra mixed term is a total derivative minus a nonnegative fourth power.
  let d (t : ℝ) := exp (h t) * (p t ^ 4 + 3 * p t ^ 2 * q t)
  have hdc : Continuous d := by unfold d; fun_prop
  have hdd (t : ℝ) : HasDerivAt (fun u => exp (h u) * p u ^ 3) (d t) t := by
    convert (hd t).exp.mul ((hd' t).pow 3) using 1
    norm_num [d]
    ring
  have hzero : (∫ t in (0 : ℝ)..π, d t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdd t)
      (hdc.intervalIntegrable _ _)]
    have h₀ := hp 0
    have h₁ := hpp 0
    simp only [zero_add] at h₀ h₁
    rw [h₀, h₁, sub_self]
  have hg (t : ℝ) : g t ^ 2 = exp (h t) := by
    unfold g
    rw [sq, ← Real.exp_add, add_halves]
  have he (t : ℝ) : exp (h t) * p t ^ 2 = 4 * f t ^ 2 := by
    unfold f
    rw [div_pow, mul_pow, hg]
    ring
  have hcmp (t : ℝ) : 4 * b t ^ 2 ≤ exp (h t) * q t ^ 2 + (1 / 3 : ℝ) * d t := by
    unfold b d
    rw [mul_pow, hg]
    linarith only [mul_nonneg (Real.exp_pos (h t)).le (pow_nonneg (sq_nonneg (p t)) 2)]
  have hc₁ : Continuous (fun t => exp (h t) * q t ^ 2) := by fun_prop
  have hc₂ : Continuous (fun t => (1 / 3 : ℝ) * d t) := by fun_prop
  have hle := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
    ((continuous_const.mul (hbc.pow 2)).intervalIntegrable _ _)
    ((hc₁.add hc₂).intervalIntegrable _ _) (fun t _ => hcmp t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hzero] at hle
  simp_rw [he, intervalIntegral.integral_const_mul]
  linarith only [hbound, hle]

end FengWangKac.KacFisherPropagation
