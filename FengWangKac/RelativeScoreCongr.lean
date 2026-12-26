import FengWangKac.LowEnergyEntropyInterval
import FengWangKac.ParticleRatesCongr

/-!
# Changes of density representative in the relative entropy law

Each time slice may have its own exceptional null set in configuration
space. All terms in the interval law are spatial integrals, so no joint
measurability of those exceptional sets is required.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

variable {N : ℕ} {F G R : Configuration N → ℝ} {f : Velocity → ℝ}
  {P : Configuration N → Configuration N}

theorem HasWeakRelativeScore.congr (h : HasWeakRelativeScore F f P) (he : F =ᵐ[volume] G) :
    HasWeakRelativeScore G f P := by
  refine ⟨fun i => (h.integrable i).congr ?_, fun i X hx hk => ?_⟩
  · filter_upwards [he] with V hv
    rw [hv]
  refine (integral_congr_ae ?_).trans ((h.weak i X hx hk).trans (congrArg Neg.neg
    (integral_congr_ae ?_)))
  all_goals
    filter_upwards [he] with V hv
    rw [hv]

theorem EntropyPair.congr_left (h : EntropyPair F R) (he : F =ᵐ[volume] G) :
    EntropyPair G R := by
  refine ⟨?_,h.pos,(integral_congr_ae he.symm).trans h.mass,h.reference_mass,
    h.integrable.congr ?_⟩
  · filter_upwards [he,h.nonneg] with V hv hp
    rwa [← hv]
  filter_upwards [he] with V hv
  simp only [entropyDensity,hv]

theorem dissipationDensity_congr_left (he : F =ᵐ[volume] G) (P : Configuration N → Configuration N) :
    dissipationDensity F P =ᵐ[volume] dissipationDensity G P := by
  filter_upwards [he] with V hv
  simp only [dissipationDensity,hv]

theorem dissipation_congr_left (he : F =ᵐ[volume] G) (P : Configuration N → Configuration N) :
    dissipation F P = dissipation G P :=
  integral_congr_ae (dissipationDensity_congr_left he P)

theorem defectDensity_congr_right (he : F =ᵐ[volume] G) (f : Velocity → ℝ) :
    (fun V => meanFieldDefect f V * F V) =ᵐ[volume] fun V => meanFieldDefect f V * G V := by
  filter_upwards [he] with V hv
  rw [hv]

theorem integratedDefect_congr_right (he : F =ᵐ[volume] G) (f : Velocity → ℝ) :
    integratedDefect f F = integratedDefect f G :=
  integral_congr_ae (defectDensity_congr_right he f)

theorem RelativeEntropyIntervalLaw.congr
    {D E : ℝ → Configuration N → ℝ} {u : ℝ → Velocity → ℝ}
    {A : ℝ → Configuration N → Configuration N}
    (h : RelativeEntropyIntervalLaw D u A) (he : ∀ t, 0 ≤ t → D t =ᵐ[volume] E t) :
    RelativeEntropyIntervalLaw E u A := by
  have hm {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
      ∀ᵐ s ∂volume.restrict (uIoc r t), D s =ᵐ[volume] E s := by
    rw [uIoc_of_le hrt]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact he s (hr.trans hs.1.le)
  refine ⟨?_,fun t ht => (h.nonneg t ht).trans_eq (dissipation_congr_left (he t ht) _),
    fun r t hr ht => (h.loss r t hr ht).congr_ae ?_,
    fun r t hr ht => (h.defect r t hr ht).congr_ae ?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,h.spatial] with t ht hi
    have ht' := he t (le_of_lt ht)
    exact ⟨hi.1.congr (dissipationDensity_congr_left ht' _),
      hi.2.congr (defectDensity_congr_right ht' _)⟩
  · filter_upwards [hm hr ht] with s hs
    exact dissipation_congr_left hs _
  · filter_upwards [hm hr ht] with s hs
    exact integratedDefect_congr_right hs _
  intro r t hr ht
  rw [← normalizedEntropy_congr_left (he t (hr.trans ht)),
    ← normalizedEntropy_congr_left (he r hr)]
  refine (h.inequality r t hr ht).trans_eq (congrArg (_ + ·)
    (intervalIntegral.integral_congr_ae_restrict ?_))
  filter_upwards [hm hr ht] with s hs
  rw [dissipation_congr_left hs,integratedDefect_congr_right hs]

end FengWangKac
