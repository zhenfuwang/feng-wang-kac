import FengWangKac.KacProcessEvolution

/-! # The generator martingale identity on any event of the natural past -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}

namespace Realization

theorem event (h : Realization (propagator W hn) μ Q X)
    (hs : 0 ≤ s) (hst : s ≤ t) (ha : MeasurableSet[past X s] U)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    IntervalIntegrable (fun r => ∫ x in U, kacGenerator φ (X r x) ∂Q) volume s t ∧
    (∫ x in U, φ (X t x) ∂Q) = (∫ x in U, φ (X s x) ∂Q) +
      ∫ r in s..t, ∫ x in U, kacGenerator φ (X r x) ∂Q := by
  obtain ⟨F,hF,he⟩ := h.future hs ha
  have hi : Integrable φ W.law := W.test_integrable ⟨φ,hc,hk⟩
  have hj : Integrable (kacGenerator φ) W.law := W.generator_integrable ⟨φ,hc,hk⟩
  let g := fun r => ∫ V, kacGenerator φ V * F r V
  have hx : (fun r => ∫ x in U, kacGenerator φ (X r x) ∂Q) =ᵐ[volume.restrict (uIoc s t)]
      (fun r => g (r-s)) := by
    rw [uIoc_of_le hst]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using he r hr.1.le _ hj
  obtain ⟨h₁,h₂⟩ := hF.test φ hc hk _ (sub_nonneg.mpr hst)
  have h₃ : IntervalIntegrable (fun r => g (r-s)) volume s t := by
    simpa only [zero_add,sub_add_cancel] using h₁.comp_sub_right s
  refine ⟨h₃.congr_ae hx.symm,?_⟩
  rw [he t hst _ hi,he s le_rfl _ hi,intervalIntegral.integral_congr_ae_restrict hx,
    intervalIntegral.integral_comp_sub_right,sub_self]
  exact h₂

end Realization

end FengWangKac.KacProcess
