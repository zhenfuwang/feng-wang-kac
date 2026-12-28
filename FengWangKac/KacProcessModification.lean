import FengWangKac.KacProcessRealization

/-! # Stability of the realization property under modifications -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → E}
  {P : Propagator ρ}

theorem history_congr (he : ∀ {t}, 0 ≤ t → Y t =ᵐ[Q] X t) (I : Finset (Observation E)) :
    history Y I =ᵐ[Q] history X I := by
  have hh : ∀ᵐ x ∂Q, ∀ i ∈ I, Y i.time x = X i.time x :=
    (ae_ball_iff (Finset.countable_toSet I)).mpr (fun i _ => he i.nonneg)
  filter_upwards [hh] with x hx
  exact propext (forall_congr' fun i => forall_congr' fun hi => by rw [hx i hi])

theorem Realization.modify (h : Realization P μ Q X)
    (hm : ∀ t, 0 ≤ t → Measurable (Y t)) (he : ∀ {t}, 0 ≤ t → Y t =ᵐ[Q] X t) :
    Realization P μ Q Y := by
  refine ⟨h.initial,hm,?_⟩
  intro I t ν hν
  rw [Measure.restrict_congr_set (history_congr he I),
    Measure.map_congr (ae_restrict_of_ae (he hν.nonneg)),h.residual hν]

end FengWangKac.KacProcess
