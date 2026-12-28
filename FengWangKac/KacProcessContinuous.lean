import FengWangKac.KacProcessVersion
import FengWangKac.KacProcessModification

/-! # Continuous Markov dynamics with simultaneous pathwise conservation -/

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
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

/-- The full-measure event is independent of time. -/
def Conservative (Q : Measure Ω) (X : ℝ → Ω → Configuration N) : Prop :=
  ∀ᵐ x ∂Q, ContinuousOn (fun t => X t x) (Ici 0) ∧
    ∀ t, 0 ≤ t → momentumEnergy (X t x) = momentumEnergy (X 0 x)

theorem Realization.continuous_version [IsFiniteMeasure Q]
    (h : Realization (propagator W hn) μ Q X) :
    Realization (propagator W hn) μ Q (version X) ∧ Conservative Q (version X) := by
  have hv := h.modify (fun t _ => h.version_measurable t) (fun ht => h.version_eq ht)
  have hc := h.version_continuous
  exact ⟨hv,hc.and (hv.diffusion_identity.ae_momentumEnergy_ito hc)⟩

theorem continuous_process (hn : 0 < N) (hm : μ ≤ W.law) :
    ∃ (Q : Measure (Answers (Configuration N))) (X : ℝ → Answers (Configuration N) → Configuration N),
      Q Set.univ = μ Set.univ ∧ Realization (propagator W hn) μ Q X ∧ Conservative Q X := by
  obtain ⟨Q,X,hQ,h⟩ := realize (propagator W hn) hm
  letI := isFiniteMeasure_of_le _ hm
  letI : IsFiniteMeasure Q := ⟨by rw [hQ]; exact measure_lt_top _ _⟩
  exact ⟨Q,version X,hQ,h.continuous_version⟩

end FengWangKac.KacProcess
