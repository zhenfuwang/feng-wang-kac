import FengWangKac.SharpPowerCutoff

/-!
# Passing to the limit under a varying integrable bound

The extra majorant from the diagonal cutoff has a vanishing integral,
so the sequence need not admit one common dominating function.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace FengWangKac.Sharp.PowerLocal

theorem varying_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f Z : ℕ → X → ℝ} {u z : X → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hl : ∀ᵐ V ∂μ, Tendsto (fun n => f n V) atTop (𝓝 (u V)))
    (hZ : ∀ n, Integrable (Z n) μ) (hz : Integrable z μ)
    (hZlim : ∀ᵐ V ∂μ, Tendsto (fun n => Z n V) atTop (𝓝 (z V)))
    (hb : ∀ n, ∀ᵐ V ∂μ, |f n V| ≤ Z n V)
    (hB : Tendsto (fun n => ∫ V, Z n V ∂μ) atTop (𝓝 (∫ V, z V ∂μ))) :
    (∀ n, Integrable (f n) μ) ∧ Tendsto (fun n => ∫ V, f n V ∂μ) atTop
      (𝓝 (∫ V, u V ∂μ)) := by
  have hu : ∀ᵐ V ∂μ, |u V| ≤ z V := by
    filter_upwards [ae_all_iff.mpr hb,hl,hZlim] with V hV h₁ h₂
    exact le_of_tendsto_of_tendsto h₁.abs h₂ (Eventually.of_forall hV)
  have hi (n : ℕ) : Integrable (f n) μ := by
    exact (hZ n).mono' (hf n) (by simpa only [Real.norm_eq_abs] using hb n)
  have hi' : Integrable u μ := hz.mono' (aestronglyMeasurable_of_tendsto_ae _ hf hl)
    (by simpa only [Real.norm_eq_abs] using hu)
  have he : Tendsto (fun n => ∫ V, |f n V - u V| ∂μ) atTop (𝓝 0) := by
    refine tendsto_integral_zero_of_varying_bound (fun n => ((hi n).sub hi').abs)
      (fun n => (hZ n).add hz) (hz.add hz) ?_ ?_ ?_ ?_ ?_
    · filter_upwards [hu] with V hv
      exact add_nonneg ((abs_nonneg _).trans hv) ((abs_nonneg _).trans hv)
    · intro n
      filter_upwards [hb n,hu] with V h₁ h₂
      exact ⟨abs_nonneg _,(abs_sub _ _).trans (add_le_add h₁ h₂)⟩
    · filter_upwards [hl] with V hv
      simpa only [sub_self,abs_zero] using (hv.sub (tendsto_const_nhds (x := u V))).abs
    · filter_upwards [hZlim] with V hv
      exact hv.add tendsto_const_nhds
    · simp_rw [integral_add' (hZ _) hz,integral_add' hz hz]
      exact hB.add tendsto_const_nhds
  refine ⟨hi,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) he
  rw [Real.norm_eq_abs,← integral_sub (hi n) hi']
  exact abs_integral_le_integral_abs

end FengWangKac.Sharp.PowerLocal
