import FengWangKac.ParticleMollifier

/-!
# Limits of particle integrals with moving majorants

When a nonnegative majorant has constant integral, converges pointwise,
and loses no mass in the limit, it controls L¹ convergence of the
dominated integrands. The integral bound remains uniform along the
whole sequence.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Topology

namespace FengWangKac

variable {N : ℕ}

/-- Estimates used to integrate a spatial limit over a second variable. -/
structure ParticleIntegralLimit (f : ℕ → Configuration N → ℝ) (u : Configuration N → ℝ)
    (B : ℝ) : Prop where
  integrable : ∀ n, Integrable (f n)
  integrable_limit : Integrable u
  integral_abs_le : ∀ n, (∫ V, |f n V|) ≤ B
  tendsto_abs_sub : Tendsto (fun n => ∫ V, |f n V - u V|) atTop (𝓝 0)
  tendsto : Tendsto (fun n => ∫ V, f n V) atTop (𝓝 (∫ V, u V))

namespace ParticleIntegralLimit

variable {f : ℕ → Configuration N → ℝ} {u : Configuration N → ℝ} {B : ℝ}

theorem bound (h : ParticleIntegralLimit f u B) (n : ℕ) : |∫ V, f n V| ≤ B :=
  abs_integral_le_integral_abs.trans (h.integral_abs_le n)

theorem bound_limit (h : ParticleIntegralLimit f u B) : |∫ V, u V| ≤ B :=
  le_of_tendsto h.tendsto.abs (Eventually.of_forall h.bound)

/-- Dominated convergence with a different integrable majorant at each step. -/
theorem of_majorant {Z : ℕ → Configuration N → ℝ} {z : Configuration N → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) volume)
    (hl : ∀ᵐ V ∂volume, Tendsto (fun n => f n V) atTop (𝓝 (u V)))
    (hZ : ∀ n, Integrable (Z n)) (hz : Integrable z)
    (hZlim : ∀ᵐ V ∂volume, Tendsto (fun n => Z n V) atTop (𝓝 (z V)))
    (hb : ∀ n, ∀ᵐ V ∂volume, |f n V| ≤ Z n V)
    (hB : ∀ n, (∫ V, Z n V) = B) (hB' : (∫ V, z V) = B) :
    ParticleIntegralLimit f u B := by
  have hu : ∀ᵐ V ∂volume, |u V| ≤ z V := by
    filter_upwards [ae_all_iff.mpr hb,hl,hZlim] with V hV h₁ h₂
    exact le_of_tendsto_of_tendsto h₁.abs h₂ (Eventually.of_forall hV)
  have hi (n : ℕ) : Integrable (f n) := by
    exact (hZ n).mono' (hf n) (by simpa only [Real.norm_eq_abs] using hb n)
  have hi' : Integrable u := hz.mono' (aestronglyMeasurable_of_tendsto_ae _ hf hl)
    (by simpa only [Real.norm_eq_abs] using hu)
  have he : Tendsto (fun n => ∫ V, |f n V - u V|) atTop (𝓝 0) := by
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
    · apply tendsto_const_nhds.congr
      intro n
      rw [integral_add' (hZ n) hz,integral_add' hz hz,hB,hB']
  refine ⟨hi,hi',fun n => (integral_mono_ae (hi n).abs (hZ n) (hb n)).trans_eq (hB n),he,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) he
  rw [Real.norm_eq_abs,← integral_sub (hi n) hi']
  exact abs_integral_le_integral_abs

end ParticleIntegralLimit
end FengWangKac
