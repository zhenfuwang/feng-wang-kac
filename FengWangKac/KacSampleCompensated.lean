import FengWangKac.KacSamplePhase

/-! # Characteristic identity for the compensated Kac observable -/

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

def martingalePart (φ : Configuration N → ℝ) (X : ℝ → Ω → Configuration N) :=
  Ito.compensated (observation φ X) (action φ X)

namespace Sample

variable [IsFiniteMeasure Q] (h : Sample W hn μ Q X)
include h

theorem compensated_phase (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Ito.Balance Q h.filtration (Ito.wave (martingalePart φ X))
      (Ito.damping (martingalePart φ X) (variation φ X)) :=
  (h.phase_balance hc hk).centered
    (ae_of_all _ fun x => (hc.continuous.comp (h.continuous x)).continuousOn)
    (hc.continuous.measurable.comp (h.adapted le_rfl)) (h.drift_rate hc hk)

theorem compensated_continuous (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ∀ᵐ x ∂Q, ContinuousOn (fun t => martingalePart φ X t x) (Ici 0) :=
  (h.drift_rate hc hk).compensated_continuous (X := observation φ X)
    (ae_of_all _ fun x => (hc.continuous.comp (h.continuous x)).continuousOn)

end Sample

end FengWangKac.KacProcess
