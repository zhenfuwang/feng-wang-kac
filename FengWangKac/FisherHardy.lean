import FengWangKac.FisherHardyRegularized

/-!
# Uniform inverse-square estimate from Fisher information

Fatou's lemma removes the regularization at every fixed center. The
constant is independent of both the center and the pointwise size of
the density. Normalization is unnecessary.
-/

noncomputable section
open MeasureTheory Real Filter
open scoped Topology

namespace FengWangKac

open FisherHardy

theorem fisher_hardy {f : Velocity → ℝ} {I : ℝ}
    (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v) (hi : Integrable f)
    (hF : Integrable (fun v => ‖logGradient f v‖ ^ 2 * f v))
    (hb : (∫ v, ‖logGradient f v‖ ^ 2 * f v) ≤ I) (y : Velocity) :
    Integrable (fun v => (‖v-y‖ ^ 2)⁻¹ * f v) ∧
      (∫ v, (‖v-y‖ ^ 2)⁻¹ * f v) ≤ I := by
  let e := fun n : ℕ => 1 / ((n:ℝ) + 1)
  let X := fun (n : ℕ) (v : Velocity) => radius (e n) y v * f v
  let Y := fun v : Velocity => (‖v-y‖ ^ 2)⁻¹ * f v
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have hX (n : ℕ) : Integrable (X n) ∧ (∫ v, X n v) ≤ I :=
    (regularized hd hp hi hF (he n) y).imp_right (fun h => h.trans hb)
  have hX' (n : ℕ) : 0 ≤ᵐ[volume] X n := ae_of_all _ fun v =>
    mul_nonneg (radius_pos (he n) y v).le (hp v).le
  have hY : 0 ≤ᵐ[volume] Y := ae_of_all _ fun v => mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hp v).le
  have ht : ∀ᵐ v ∂volume, Tendsto (fun n => X n v) atTop (𝓝 (Y v)) := by
    filter_upwards [ae_velocity_ne y] with v hv
    have hr : 0 < ‖v-y‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hv.symm) _
    have hl : Tendsto (fun n => ‖v-y‖ ^ 2 + e n) atTop (𝓝 (‖v-y‖ ^ 2)) := by
      simpa only [add_zero,e] using
        (tendsto_const_nhds (x := ‖v-y‖ ^ 2)).add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [X,Y,radius,inv_pow] using (hl.inv₀ hr.ne').mul_const (f v)
  have hl : (∫⁻ v, ENNReal.ofReal (Y v)) ≤ ENNReal.ofReal I := by
    refine le_trans (le_trans (lintegral_congr_ae ?_).le (lintegral_liminf_le'
      (fun n => (hX n).1.aemeasurable.ennreal_ofReal))) ?_
    · filter_upwards [ht] with v hv
      exact (ENNReal.tendsto_ofReal hv).liminf_eq.symm
    · refine liminf_le_of_frequently_le ?_
      refine Eventually.frequently (Eventually.of_forall fun n => ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hX n).1 (hX' n)]
      exact ENNReal.ofReal_le_ofReal (hX n).2
  have hy : Integrable Y := ⟨aestronglyMeasurable_of_tendsto_ae _
    (fun n => (hX n).1.aestronglyMeasurable) ht,
    (hasFiniteIntegral_iff_ofReal hY).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  have hI := (integral_nonneg_of_ae (hX' 0)).trans (hX 0).2
  exact ⟨hy,(ENNReal.ofReal_le_ofReal_iff hI).mp
    ((ofReal_integral_eq_lintegral_ofReal hy hY).trans_le hl)⟩

end FengWangKac
