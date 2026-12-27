import FengWangKac.SharpDualTwistBounds

/-! # Dual costs on the original particle space for the skew field and its charge -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {k : ℕ} {μ : Measure Velocity} {d : Layout N n k}


def twistCost (l L G H : ℝ) (r : ℕ) := 64 * (2 * skewCost l L G H r * multiplierCost l L r)

theorem Frame.twist_expense (h : Frame l L G H p M r f P R A)
    (t : Observable P f g φ D) (d : Layout N n k) (hn : 0 < n)
    (hk : N/3 ≤ k) (hs : N ≤ 4*k) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    ExpenseBound μ R (2-p) (twistField d μ φ) (twistCost l L G H r * D) := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  have hr : (1:ℝ) ≤ r := by exact_mod_cast h.order
  have hkn := h.size.trans (Nat.cast_le.mpr hk)
  have he := trailing_positive h.lower h.upper h.profile (by linarith) d
  have hb := (bracket_power h.lower h.upper h.profile (by decide : 0 < 2)).1
  obtain ⟨hi,hu⟩ := h.weighted_block t d hn measurable_multiplier
    (multiplier_moment h.lower h.upper h.order (by linarith) h.profile)
  refine expense_of_le h.ratio.meas h.ratio.pos (twistField_meas d t.cont)
    (hi.const_mul 64) ?_ ?_
  · rw [integral_const_mul,twistCost,mul_assoc 64]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  filter_upwards [h.ratio.pos,he] with V hv hV
  exact twistField_bound t.cont hb d h.positive hs _ _ hv hV

theorem Frame.charge_cost {Z : Configuration k → ℝ}
    (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    (d : Layout N n k) (hn : 0 < n) (hz : Measurable Z)
    (hb : Moment (law (h.profile.toPositiveDensity.law : Measure Velocity) k) r
      (fun W => Z W^2) B) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    let T := sampleCost (trailing d) R (2-p) Z (twistCharge μ φ)
    Integrable T (law μ N) ∧ (∫ V, T V ∂law μ N) ≤ n * (2 * skewCost l L G H r * B * D) := by
  intro μ T
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  have hb' := (bracket_power h.lower h.upper h.profile (by decide : 0 < 2)).1
  obtain ⟨hi,hu⟩ := h.weighted_block t d hn hz hb
  have hm : Measurable T := sampleCost_measurable _ _ h.ratio.meas hz (twistCharge_meas t.cont)
  have ht : ∀ᵐ V ∂law μ N, 0 ≤ T V ∧
      T V ≤ n * weightedBlock d μ φ R (2-p) Z V := by
    filter_upwards [h.ratio.pos] with V hv
    exact ⟨mul_nonneg (Real.rpow_nonneg hv _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      sampleCost_bound t.cont hb' d _ _ _ hv⟩
  have it : Integrable T (law μ N) := by
    refine (hi.const_mul (n:ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ht] with V hv
    exact (Real.norm_of_nonneg hv.1).trans_le hv.2
  refine ⟨it,(integral_mono_ae it (hi.const_mul (n:ℝ)) (ht.mono fun _ hv => hv.2)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end FengWangKac.Sharp.DualFlux
