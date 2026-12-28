import FengWangKac.SharpTailReference

/-!
# Identifying the time-dependent power references

The original density uses the logarithmic derivative in divergence
form. The smoothed density includes the scalar commutation error.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.Sharp

variable {N : ℕ} {l L U H h : ℝ} {u : ℝ → Velocity → ℝ}

theorem PowerData.smooth_continuous_time (d : PowerData l L U H u)
    (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0)) (h : ℝ) (v : Velocity) :
    ContinuousOn (fun t => smooth h (u t) v) (Ici 0) := by
  refine continuousOn_of_dominated (F := fun t y => kernel y • u t (v - h • y))
    (fun t h₁ => (smooth_integrable (d.diff t h₁).continuous h v).aestronglyMeasurable)
    ?_ (kernel_integrable.norm.mul_const L) ?_
  · intro t h₁
    filter_upwards with y
    rw [norm_smul,Real.norm_of_nonneg ((d.profile t h₁).pos _).le]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine ((d.profile t h₁).pointwise_bounds (d.diff t h₁).continuous _).2.trans ?_
    exact mul_le_of_le_one_right d.upper.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.lower.le)
        (sq_nonneg _)))
  · filter_upwards with y
    exact continuousOn_const.smul (ht _)

theorem Slice.mean_continuous {f : Velocity → ℝ} (d : Slice l L U H f) :
    Continuous (meanDefect f) := by
  have hc := d.profile.meanFlux_regular d.lower d.upper d.regular d.flux
  exact (divergence_cont hc).add (hc.continuous.inner d.flux.diff.continuous)

theorem PowerData.smooth_power_reference (d : PowerData l L U H u)
    (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0)) (hh : 0 < h) (hh' : h ≤ 1) (T : ℝ) :
    PowerReference (N := N) (fun t => tensorDensity (smooth h (u t)))
      (fun t => productScore (smooth h (u t))) (fun t => smoothRate h (u t)) T := by
  have g := d.smoothed hh hh'
  have e := d.equations hh hh'
  let w := fun t v => meanDefect (smooth h (u t)) v + scalarError h (u t) v
  refine product_power_reference_positive (w := w) (M := 2 * linearScale l L U H)
    (g 1 one_pos).lower (g 1 one_pos).upper
    (d.averaged_profile hh hh') (fun t h₁ => (smooth_contDiff (d.diff t h₁).continuous hh).continuous)
    (fun t h₁ => (g t h₁).flux) (d.smooth_continuous_time ht h)
    (fun t h₁ => smooth_contDiff (d.diff t h₁.le).continuous hh)
    (fun t h₁ v => ((e t h₁).logarithm v).1) ?_ ?_ T
  · intro t h₁
    exact (g t h₁).mean_continuous.add ((d.slice t h₁).scalar_continuous hh hh')
  intro t h₁ v
  exact ((e t h₁).logarithm v).2.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (bracket_ge_one _) (by decide : 2 ≠ (0:ℕ)))
    (mul_nonneg zero_le_two (linearScale_nonneg _ _ _ _)))

theorem PowerData.power_reference (d : PowerData l L U H u)
    (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (T : ℝ) :
    PowerReference (N := N) (fun t => tensorDensity (u t))
      (fun t => productScore (u t)) (fun t => meanRate (u t)) T := by
  refine product_power_reference_positive (w := fun t => meanDefect (u t)) (M := linearScale l L U H)
    d.lower d.upper d.profile (fun t h₁ => (d.diff t h₁).continuous) d.flux ht
    (fun _ h₁ => smooth_density_slice hs h₁) ?_
    (fun t h₁ => (d.slice t h₁).mean_continuous) ?_ T
  · intro t h₁
    have r := d.slice t h₁
    exact (d.equation t h₁).log_derivative r.diff r.profile.pos
      ((r.profile.meanFlux_regular d.lower d.upper r.regular r.flux).differentiable le_rfl)
  intro t h₁ v
  exact (d.flux t h₁).meanDefect_bound ((d.profile t h₁.le).fluxWeight d.lower d.upper) v

theorem Reference.smooth_continuous_time (d : Reference l L U H u)
    (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0)) (h : ℝ) (v : Velocity) :
    ContinuousOn (fun t => smooth h (u t) v) (Ici 0) :=
  d.powerData.smooth_continuous_time ht h v

theorem Reference.smooth_power_reference (d : Reference l L U H u)
    (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0)) (hh : 0 < h) (hh' : h ≤ 1) (T : ℝ) :
    PowerReference (N := N) (fun t => tensorDensity (smooth h (u t)))
      (fun t => productScore (smooth h (u t))) (fun t => smoothRate h (u t)) T :=
  d.powerData.smooth_power_reference ht hh hh' T

theorem Reference.power_reference (d : Reference l L U H u)
    (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (T : ℝ) :
    PowerReference (N := N) (fun t => tensorDensity (u t))
      (fun t => productScore (u t)) (fun t => meanRate (u t)) T :=
  d.powerData.power_reference ht hs T

end FengWangKac.Sharp
