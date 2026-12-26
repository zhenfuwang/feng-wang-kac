import FengWangKac.WeakMass
import FengWangKac.WeakTimeMassLimit

/-!
# Mass conservation under a finite-time Gaussian upper estimate

The polynomial comparison gives a Gaussian whose amplitude can grow
exponentially with time. A compensating time factor provides a single
integrable majorant for the continuity argument. On each finite cylinder
the adjoint equation is estimated using the amplitude at the final time.
This proves conservation before any uniform lower trace bound is available.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {A α K : ℝ}

namespace WeakTimeMass

private theorem continuous_truncated (h : IsClassicalLandauSolution f σ) (hα : 0 < α)
    (hu : ∀ t, 0 ≤ t → ∀ v, f t v ≤ A * exp (K * t) * exp (-α * ‖v‖ ^ 2)) :
    ContinuousOn (Function.uncurry (truncatedMass f)) (Ici 0 ×ˢ univ) := by
  have hc (t : ℝ) (ht : 0 ≤ t) : Continuous (f t) :=
    continuousOn_univ.mp (h.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht,mem_univ _⟩))
  have hχ (r : ℝ) : Continuous (massCutoff r) :=
    (fluxCutoff_smooth 2).continuous.comp (continuous_const.smul continuous_id)
  let F (z : ℝ × ℝ) (v : Velocity) := exp (-(K * z.1)) * (massCutoff z.2 v * f z.1 v)
  have h₁ : Continuous (fun z : ℝ × ℝ => exp (-(K * z.1))) := by fun_prop
  have h₂ : ContinuousOn (fun z => ∫ v, F z v) (Ici 0 ×ˢ univ) := by
    refine continuousOn_of_dominated
      (F := F) (fun z hz => (continuous_const.mul ((hχ z.2).mul
        (hc _ hz.1))).aestronglyMeasurable) ?_ ((gaussian_integrable_velocity hα).const_mul A) ?_
    · intro z hz
      filter_upwards with v
      have hx : 0 ≤ massCutoff z.2 v := fluxCutoff_nonneg _ _
      have hp := h.nonneg z.1 hz.1 v
      unfold F
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg hx hp)), exp_neg,
        inv_mul_le_iff₀ (exp_pos _)]
      refine (mul_le_of_le_one_left hp (fluxCutoff_le_one _ _)).trans ?_
      exact (hu z.1 hz.1 v).trans_eq (by ring)
    · filter_upwards with v
      have hx : Continuous (fun z : ℝ × ℝ => massCutoff z.2 v) :=
        (fluxCutoff_smooth 2).continuous.comp (continuous_snd.smul continuous_const)
      exact h₁.continuousOn.mul (hx.continuousOn.mul
        (h.continuous.comp (continuous_fst.prodMk continuous_const).continuousOn
          (fun _ hz => ⟨hz.1,mem_univ _⟩)))
  have h₃ : Continuous (fun z : ℝ × ℝ => exp (K * z.1)) := by fun_prop
  refine (h₃.continuousOn.mul h₂).congr ?_
  intro z _
  change truncatedMass f z.1 z.2 = exp (K * z.1) * ∫ v, F z v
  unfold F truncatedMass
  rw [integral_const_mul, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

private theorem weight_at (h : IsClassicalLandauSolution f σ)
    (hA : 0 < A) (hα : 0 < α) {t : ℝ} (ht : 0 < t)
    (hu : ∀ v, f t v ≤ A * exp (-α * ‖v‖ ^ 2)) :
    FluxWeight (f t) (A * exp (α / 3) / (α / 3)) (2 * (α / 3)) := by
  refine FluxWeight.of_gaussian (h.space t ht).continuous.aestronglyMeasurable hA.le
    (by positivity) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (h.nonneg t ht.le v), show 3 * (α / 3) = α by ring]
  exact hu v

/-- All integrations by parts are at a fixed time, so no uniform bound
in time is needed to obtain the weak equation. -/
theorem identity_of_finite_upper (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ)) (hA : 0 < A) (hα : 0 < α)
    (hu : ∀ t, 0 ≤ t → ∀ v, f t v ≤ A * exp (K * t) * exp (-α * ‖v‖ ^ 2)) :
    Identity f σ := by
  intro t ht φ hφ hc
  have hw := weight_at h (mul_pos hA (exp_pos _)) hα ht (hu t ht.le)
  exact hw.weak_mass (spatial hs t ht) hφ hc (σ t) (h.factor t ht)

end WeakTimeMass

namespace IsClassicalLandauSolution
open WeakTimeMass

/-- Conservation on every finite time horizon, for arbitrary initial mass. -/
theorem mass_eq_initial_of_finite_upper (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hA : 0 < A) (hα : 0 < α) (hK : 0 < K)
    (hu : ∀ t, 0 ≤ t → ∀ v, f t v ≤ A * exp (K * t) * exp (-α * ‖v‖ ^ 2))
    (T : ℝ) (hT : 0 ≤ T) : (∫ v, f T v) = ∫ v, f 0 v := by
  rcases hT.eq_or_lt with rfl | hT
  · rfl
  have hc := continuous_truncated h hα hu
  have he := identity_of_finite_upper h hs hA hα hu
  let B := A * exp (K * T)
  have hB : 0 < B := mul_pos hA (exp_pos _)
  let G (v : Velocity) := B * exp (-α * ‖v‖ ^ 2)
  have hg : Integrable G := (gaussian_integrable_velocity hα).const_mul B
  have hbound (s : ℝ) (hs' : s ∈ Ioo 0 T) (v : Velocity) : f s v ≤ G v :=
    (hu s hs'.1.le v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hs'.2.le hK.le)) hA.le) (exp_pos _).le)
  obtain ⟨C,hC,hb⟩ := action_bound (fluxCutoff_smooth 2) baseCutoff_compact
    (show 0 ≤ B * exp (α / 3) / (α / 3) by positivity)
    (show 0 < 2 * (α / 3) by positivity)
  have hl : truncatedMass f T 0 = truncatedMass f 0 0 := by
    refine WeakTimeMass.limit hc hT.le (C := C) (K := ∫ v, G v) (fun r hr hr' => ?_)
    refine scalar_change hT (time_section hc T r) ?_
    intro s hs'
    refine ⟨_,tested_derivative h hs he hr hs'.1,?_⟩
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hg.const_mul _)
    filter_upwards with v
    rw [norm_mul,Real.norm_of_nonneg (h.nonneg s hs'.1.le v),mul_comm (f s v)]
    have hw := weight_at h hB hα hs'.1 (hbound s hs')
    exact mul_le_mul (hb _ hw v _ (h.factor s hs'.1 v) r hr hr') (hbound s hs' v)
      (h.nonneg s hs'.1.le v) (by positivity)
  simpa only [truncatedMass,massCutoff_zero,one_mul] using hl

/-- Propagation of the mass normalization in Assumption 1.2. -/
theorem mass_of_finite_upper {a : InitialBounds} (h : IsClassicalLandauSolution f σ)
    (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hA : 0 < A) (hα : 0 < α) (hK : 0 < K)
    (hu : ∀ t, 0 ≤ t → ∀ v, f t v ≤ A * exp (K * t) * exp (-α * ‖v‖ ^ 2)) :
    ∀ t, 0 ≤ t → (∫ v, f t v) = 1 :=
  fun t ht => (h.mass_eq_initial_of_finite_upper hs hA hα hK hu t ht).trans hi.mass

end IsClassicalLandauSolution
end FengWangKac
