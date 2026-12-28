import FengWangKac.KacProcessWeighted

/-! # The generator identity tested against bounded functions of the full past -/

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

theorem martingale (h : Realization (propagator W hn) μ Q X)
    (hs : 0 ≤ s) (hst : s ≤ t) (hH : Measurable[past X s] H) (hb : ∀ x, |H x| ≤ B)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Balance Q s t (fun x => φ (X s x) * H x) (fun x => φ (X t x) * H x)
      (fun r x => kacGenerator φ (X r x) * H x) := by
  have hi : Integrable φ W.law := W.test_integrable ⟨φ,hc,hk⟩
  have hj : Integrable (kacGenerator φ) W.law := W.generator_integrable ⟨φ,hc,hk⟩
  refine weighted_of_events (u := fun x => φ (X s x)) (v := fun x => φ (X t x))
    (d := fun r x => kacGenerator φ (X r x)) (past_le h.measurable s) hst ?_
    (fun r hr => h.integral_norm_le (hs.trans hr.1) hj) hH hb
  intro A hA
  have he := h.event hs hst hA hc hk
  exact ⟨(h.comp_int hs hi).restrict,(h.comp_int (hs.trans hst) hi).restrict,
    fun r hr => (h.comp_int (hs.trans hr.1) hj).restrict,he.1,he.2⟩

end Realization

end FengWangKac.KacProcess
