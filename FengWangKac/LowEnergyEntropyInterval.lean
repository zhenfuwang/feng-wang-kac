import FengWangKac.LowEnergyEntropyDefect
import FengWangKac.KacEntropyDecay

/-!
# Relative entropy on arbitrary nonnegative time intervals

The logarithmic product test supplies an exact integral identity. The
absolute entropy law supplies an inequality. Spatial integration by parts
identifies their difference with relative dissipation and the mean-field
defect, with no assumption on the time derivative of the entropy curve.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ} {f : ℝ → Velocity → ℝ}
  {P : ℝ → Configuration N → Configuration N} {K : ℝ}

theorem LogTensorTestLaw.increment (h : LogTensorTestLaw F f)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    IntervalIntegrable (fun s => ∫ V, logTestDensity (f s) (F s) V) volume r t ∧
    referenceIntegral (f t) (F t) = referenceIntegral (f r) (F r) +
      ∫ s in r..t, ∫ V, logTestDensity (f s) (F s) V := by
  have hi := h.time_integrable r hr
  have hj := hi.symm.trans (h.time_integrable t (hr.trans hrt))
  refine ⟨hj,?_⟩
  rw [h.equation t (hr.trans hrt),h.equation r hr,add_assoc,
    intervalIntegral.integral_add_adjacent_intervals hi hj]

/-- The time evolution inequality, with separate integrability of both
terms in its time integral. -/
structure RelativeEntropyIntervalLaw (F : ℝ → Configuration N → ℝ) (f : ℝ → Velocity → ℝ)
    (P : ℝ → Configuration N → Configuration N) : Prop where
  spatial : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
    Integrable (dissipationDensity (F s) (P s)) ∧
    Integrable (fun V => meanFieldDefect (f s) V * F s V)
  nonneg : ∀ s, 0 ≤ s → 0 ≤ dissipation (F s) (P s)
  loss : ∀ r t, 0 ≤ r → r ≤ t →
    IntervalIntegrable (fun s => dissipation (F s) (P s)) volume r t
  defect : ∀ r t, 0 ≤ r → r ≤ t →
    IntervalIntegrable (fun s => integratedDefect (f s) (F s)) volume r t
  inequality : ∀ r t, 0 ≤ r → r ≤ t →
    normalizedEntropy (F t) (tensorDensity (f t)) ≤
      normalizedEntropy (F r) (tensorDensity (f r)) +
        ∫ s in r..t, -dissipation (F s) (P s) + integratedDefect (f s) (F s)

theorem relative_entropy_interval_law (hF : IsWeakKacSolution F)
    (hs : ∀ t, Function.support (F t) ⊆ lowEnergy K N)
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < f t v) (hc : ∀ t, 0 ≤ t → Continuous (f t))
    (hi : ∀ t, 0 ≤ t → Integrable (entropyDensity (F t) (tensorDensity (f t))))
    (ha : KacIntervalEntropyLaw F (fun t => absoluteScore (f t) (P t)))
    (hl : LogTensorTestLaw F f)
    (hb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), SpatialEntropyData (F t) (f t) (P t))
    (hv : ∀ r t, 0 ≤ r → r ≤ t →
      IntervalIntegrable (fun s => integratedDefect (f s) (F s)) volume r t) :
    RelativeEntropyIntervalLaw F f P := by
  have he {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
      (fun s => -dissipation (F s) (P s) + integratedDefect (f s) (F s)) =ᵐ[
        volume.restrict (uIoc r t)]
        (fun s => -dissipation (F s) (absoluteScore (f s) (P s)) -
          ∫ V, logTestDensity (f s) (F s) V) := by
    rw [uIoc_of_le hrt]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset
        (show Ioc r t ⊆ Ioi (0:ℝ) from fun _ h => hr.trans_lt h.1) hb] with s h h'
    have h₀ := hr.trans h.1.le
    exact h'.balance (hp s h₀) (hF.integrable h₀) (hs s)
  refine ⟨?_,fun s h => dissipation_nonneg (hF.nonneg s h) _,?_,hv,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,hb] with s h h'
    obtain ⟨h₁,h₂,_⟩ := h'.components (hp s (le_of_lt h)) (hF.integrable (le_of_lt h)) (hs s)
    exact ⟨h₁,h₂⟩
  · intro r t hr ht
    have iab := (ha.time_integrable r t hr ht).neg.sub (hl.increment hr ht).1
    have ih := iab.congr_ae (he hr ht).symm
    refine ((hv r t hr ht).sub ih).congr_ae (ae_of_all _ fun s => ?_)
    ring
  · intro r t hr ht
    obtain ⟨hj,hj'⟩ := hl.increment hr ht
    have hi' : IntervalIntegrable (fun s => -dissipation (F s) (absoluteScore (f s) (P s)))
        volume r t := (ha.time_integrable r t hr ht).neg
    have hde (s) (h : 0 ≤ s) := entropy_decomposition (hp s h) (hc s h)
      (hF.integrable h) (hs s) (hi s h)
    rw [hde t (hr.trans ht), hde r hr, hj', intervalIntegral.integral_congr_ae_restrict (he hr ht),
      intervalIntegral.integral_sub hi' hj, intervalIntegral.integral_neg]
    linarith only [ha.inequality r t hr ht]

end FengWangKac
