import FengWangKac.KacResolventConvexRule
import FengWangKac.KacResolventConvexAbs

/-!
# Dissipativity of the Kac generator in weighted L¹

For the smooth convex approximation of the absolute value, the quadratic
term in the generator chain rule has a favorable sign. Integration removes
the generator term, and dominated convergence gives the resolvent estimate.
Energy multipliers commute with the generator, so the unweighted estimate
applied to a weighted test yields the estimate for all nonnegative smooth
energy weights. No growth condition on the weight is needed.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {φ : Configuration N → ℝ} {h : ℝ} {w : ℝ → ℝ}

theorem integrable_kac_resolvent (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (h : ℝ) : Integrable (fun V => φ V - h * kacGenerator φ V) :=
  (hφ.continuous.integrable_of_hasCompactSupport hk).sub'
    ((kacGenerator_integral φ hφ hk).1.const_mul h)

namespace KacResolventConvex

theorem integral_comparison (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    (∫ V, approxAbs ε (φ V)) ≤ ∫ V, |φ V - h * kacGenerator φ V| := by
  let g := approxAbs ε ∘ φ
  have hg : ContDiff ℝ ∞ g := (smooth hε).comp hφ
  have hgk : HasCompactSupport g := hk.comp_left (zero hε)
  have hi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgk
  obtain ⟨hL,hL0⟩ := kacGenerator_integral g hg hgk
  have he : (∫ V, g V - h * kacGenerator g V) = ∫ V, approxAbs ε (φ V) := by
    rw [integral_sub hi (hL.const_mul h),integral_const_mul,hL0,mul_zero,sub_zero]
    rfl
  rw [← he]
  refine integral_mono_ae (integrable_kac_resolvent hg hgk h)
    (integrable_kac_resolvent hφ hk h).abs ?_
  filter_upwards [kacGenerator_comp_scalar_ae (smooth hε) hφ] with V hv
  apply comparison hε hh
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (second_nonneg hε (φ V)) (collisionForm_nonneg _ _))) hv.ge

theorem integral_limit (hi : Integrable φ) :
    Tendsto (fun n : ℕ => ∫ V, approxAbs (1 / ((n : ℝ) + 1)) (φ V))
      atTop (𝓝 (∫ V, |φ V|)) := by
  refine tendsto_integral_of_dominated_convergence (fun V => |φ V|) ?_ hi.abs ?_ ?_
  · intro n
    exact ((smooth (ε := 1 / ((n : ℝ) + 1)) (by positivity)).continuous.comp_aestronglyMeasurable
      hi.aestronglyMeasurable)
  · intro n
    filter_upwards with V
    rw [Real.norm_eq_abs]
    exact abs_le (by positivity) _
  · exact ae_of_all _ fun V => limit (φ V)

/-- Commutation with energy multipliers identifies the weighted resolvent
almost everywhere, including for weights with zeros. -/
theorem weight_ae (hφ : ContDiff ℝ ∞ φ) (h : ℝ) (hw : ContDiff ℝ ∞ w)
    (hn : ∀ x, 0 ≤ x → 0 ≤ w x) :
    (fun V => |(w ∘ energy) V * φ V - h * kacGenerator ((w ∘ energy) * φ) V|) =ᵐ[volume]
      (fun V => |φ V - h * kacGenerator φ V| * w (energy V)) := by
  filter_upwards [kacGenerator_mul_energy_ae (hw.differentiable (by simp)) hφ] with V hv
  rw [hv,Function.comp_apply,mul_left_comm h,← mul_sub,abs_mul,
    abs_of_nonneg (hn _ ((Nat.cast_nonneg N).trans (energy_ge_count V))),mul_comm]

end KacResolventConvex

/-- The unweighted L¹ resolvent estimate on smooth compact tests. -/
theorem kacGenerator_dissipative (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hh : 0 ≤ h) : (∫ V, |φ V|) ≤ ∫ V, |φ V - h * kacGenerator φ V| :=
  le_of_tendsto' (KacResolventConvex.integral_limit
    (hφ.continuous.integrable_of_hasCompactSupport hk))
    (fun _ => KacResolventConvex.integral_comparison hφ hk hh (by positivity))

/-- The generator has zero mean for every smooth energy weight. This
identity holds even for signed weights. -/
theorem kacGenerator_integral_weighted (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hw : ContDiff ℝ ∞ w) :
    Integrable (fun V => kacGenerator φ V * w (energy V)) ∧
    (∫ V, kacGenerator φ V * w (energy V)) = 0 := by
  have he : kacGenerator ((w ∘ energy) * φ) =ᵐ[volume]
      fun V => kacGenerator φ V * w (energy V) := by
    filter_upwards [kacGenerator_mul_energy_ae (hw.differentiable (by simp)) hφ] with V hv
    exact hv.trans (mul_comm _ _)
  obtain ⟨hi,hz⟩ := kacGenerator_integral ((w ∘ energy) * φ) ((hw.comp contDiff_energy).mul hφ)
    hk.mul_left
  exact ⟨hi.congr he,(integral_congr_ae he).symm.trans hz⟩

theorem integrable_kac_resolvent_weighted (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (h : ℝ) (hw : ContDiff ℝ ∞ w) (hn : ∀ x, 0 ≤ x → 0 ≤ w x) :
    Integrable (fun V => |φ V - h * kacGenerator φ V| * w (energy V)) :=
  (integrable_kac_resolvent ((hw.comp contDiff_energy).mul hφ) hk.mul_left h).abs.congr
    (KacResolventConvex.weight_ae hφ h hw hn)

/-- Every smooth nonnegative function of the energy is an admissible
weight in the L¹ estimate for the implicit Euler step. -/
theorem kacGenerator_dissipative_weighted (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hh : 0 ≤ h) (hw : ContDiff ℝ ∞ w) (hn : ∀ x, 0 ≤ x → 0 ≤ w x) :
    (∫ V, |φ V| * w (energy V)) ≤ ∫ V, |φ V - h * kacGenerator φ V| * w (energy V) := by
  have he (V : Configuration N) : |(w ∘ energy) V * φ V| = |φ V| * w (energy V) := by
    rw [Function.comp_apply,abs_mul,
      abs_of_nonneg (hn _ ((Nat.cast_nonneg N).trans (energy_ge_count V))),mul_comm]
  have H := kacGenerator_dissipative ((hw.comp contDiff_energy).mul hφ) hk.mul_left hh
  simp only [he] at H
  exact H.trans_eq (integral_congr_ae (KacResolventConvex.weight_ae hφ h hw hn))

end FengWangKac
