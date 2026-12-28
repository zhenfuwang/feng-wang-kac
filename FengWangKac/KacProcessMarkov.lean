import FengWangKac.KacProcessPast

/-! # The Markov property for every event in the natural past -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X : ℝ → Ω → E}

namespace Realization

theorem restricted_le (h : Realization P μ Q X) (hs : 0 ≤ s) (A : Set Ω) :
    (Q.restrict A).map (X s) ≤ ρ := by
  refine (Measure.map_mono Measure.restrict_le_self (h.measurable s hs)).trans ?_
  rw [h.marginal hs]
  exact P.bound h.initial hs

theorem markov [IsFiniteMeasure ρ] (h : Realization P μ Q X) (hs : 0 ≤ s) (hst : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[past X s] A) :
    (Q.restrict A).map (X t) = P.act (t-s) ((Q.restrict A).map (X s)) := by
  have ht := hs.trans hst
  have hd := sub_nonneg.mpr hst
  have hm := past_le h.measurable s
  induction A, ha using MeasurableSpace.induction_on_inter
      (show past X s = MeasurableSpace.generateFrom (cylinders X s) from rfl) (cylinders_pi X s) with
  | empty => simp [P.vanish hd]
  | basic A hA =>
    obtain ⟨I,hi,rfl⟩ := hA
    exact h.finite hs hst hi
  | compl A hA ih =>
    have he (r) (hr : 0 ≤ r) :
        (Q.restrict A).map (X r) + (Q.restrict Aᶜ).map (X r) = Q.map (X r) := by
      rw [← Measure.map_add _ _ (h.measurable r hr),Measure.restrict_add_restrict_compl (hm _ hA)]
    have hu := he t ht
    have hb : (Q.restrict A).map (X s) + (Q.restrict Aᶜ).map (X s) ≤ ρ := by
      rw [he s hs,h.marginal hs]
      exact P.bound h.initial hs
    have hx := P.add hb hd
    rw [he s hs,h.marginal hs,P.compose h.initial hs hd,add_sub_cancel,
      ← h.marginal ht,← ih] at hx
    have hq := hu.trans hx
    letI := isFiniteMeasure_of_le _ (h.restricted_le ht A)
    ext B _
    exact (ENNReal.add_right_inj (measure_ne_top ((Q.restrict A).map (X t)) B)).mp
      (congrArg (fun m => m B) hq)
  | iUnion f hfd hfm ih =>
    have he (r) (hr : 0 ≤ r) :
        (Q.restrict (⋃ i, f i)).map (X r) = Measure.sum (fun i => (Q.restrict (f i)).map (X r)) := by
      rw [Measure.restrict_iUnion hfd (fun i => hm _ (hfm i)),Measure.map_sum
        (h.measurable _ hr).aemeasurable]
    have hb := h.restricted_le hs (⋃ i, f i)
    rw [he s hs] at hb
    rw [he t ht,he s hs,P.sum hb hd]
    exact congrArg Measure.sum (funext ih)

end Realization

end FengWangKac.KacProcess
