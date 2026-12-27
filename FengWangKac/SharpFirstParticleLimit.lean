import FengWangKac.SharpFirstMajorMoment
import FengWangKac.SharpTailIntegrability

/-! # Removing the velocity cutoff from the particle flux -/

noncomputable section
open MeasureTheory Real Filter
open scoped ContDiff Topology
namespace FengWangKac.Sharp.First

variable {n : ℕ} {P : Configuration n → ℝ} {A : Configuration n → Configuration n}
    {q W : Velocity → ℝ} {D : ℝ}

theorem frozen_measurable (hi : Integrable P) (ha : AEMeasurable A volume)
    (hq : ContDiff ℝ ∞ q) :
    AEStronglyMeasurable (fun V => frozenPairing (weight q) V (A V) * P V) volume := by
  have hc : Continuous (fun V : Configuration n => fun i => gradient q (V i)) :=
    continuous_pi fun i => (Bernstein.smooth_gradient hq).continuous.comp (continuous_apply i)
  have hu := mixed_measurable ha hc.aemeasurable
  refine (hu.aestronglyMeasurable.mul hi.aestronglyMeasurable).congr ?_
  filter_upwards with V
  simp only [frozenPairing,collisionFlux,weight_gradient,Pi.mul_apply,KacEntropyYoung.mixed]

theorem frozen_limit (hq : ContDiff ℝ ∞ q) (V p : Configuration n) :
    ∀ᶠ m in atTop, frozenPairing (weight (fun v => cutoff m v * q v)) V p =
      frozenPairing (weight q) V p := by
  have hu := eventually_all.mpr (fun i => truncate_limit hq (V i))
  filter_upwards [hu] with m hm
  simp only [frozenPairing,collisionFlux,weight_gradient,hm]

theorem particle_limit (hn : 0 < n) (hi : Integrable P) (hp : 0 ≤ᵐ[volume] P)
    (ha : AEMeasurable A volume) (hd : Integrable (dissipationDensity P A))
    (hq : ContDiff ℝ ∞ q) (hw : ∀ m v, ‖gradient (fun x => cutoff m x * q x) v‖^4 ≤ W v)
    (hm : Integrable (fun V => particleMajor W V * P V))
    (hb : (∫ V, particleMajor W V * P V) ≤ D) :
    (∀ m, ‖weakRate P A (fun v => cutoff m v * q v)‖ ≤
      ((n:ℝ) * dissipation P A + D) / n) ∧
    Tendsto (fun m => weakRate P A (fun v => cutoff m v * q v)) atTop (𝓝 (weakRate P A q)) := by
  let X (m : ℕ) (V : Configuration n) :=
    frozenPairing (weight (fun v => cutoff m v * q v)) V (A V) * P V
  let Y (V : Configuration n) :=
    (n:ℝ) * dissipationDensity P A V + particleMajor W V * P V
  have hY : Integrable Y := (hd.const_mul _).add'' hm
  have hX (m : ℕ) : AEStronglyMeasurable (X m) volume :=
    frozen_measurable hi ha ((cutoff_smooth m).mul hq)
  have hu (m : ℕ) : ∀ᵐ V ∂volume, ‖X m V‖ ≤ Y V := by
    filter_upwards [hp] with V hv
    unfold X
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hv]
    refine (mul_le_mul_of_nonneg_right (frozen_bound (hw m) V (A V)) hv).trans_eq ?_
    unfold Y
    rw [dissipationDensity,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),add_mul]
  constructor
  · intro m
    rw [weakRate,signedRate,norm_div,norm_neg,Real.norm_natCast]
    refine div_le_div_of_nonneg_right ((norm_integral_le_of_norm_le hY (hu m)).trans ?_)
      (Nat.cast_nonneg _)
    unfold Y
    rw [integral_add (hd.const_mul _) hm,integral_const_mul]
    exact add_le_add le_rfl hb
  · have he : Tendsto (fun m => ∫ V, X m V) atTop
        (𝓝 (∫ V, frozenPairing (weight q) V (A V) * P V)) := by
      refine tendsto_integral_of_dominated_convergence Y hX hY hu ?_
      filter_upwards with V
      apply tendsto_const_nhds.congr'
      filter_upwards [frozen_limit hq V (A V)] with m hm
      simp only [X,hm]
    exact he.neg.div_const _

end FengWangKac.Sharp.First
