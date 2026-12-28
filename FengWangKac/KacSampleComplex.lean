import FengWangKac.KacSampleEvolution

/-! # Complex past weights for real smooth particle observables -/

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

theorem Sample.complex_balance [IsFiniteMeasure Q] (h : Sample W hn μ Q X)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Ito.Balance Q h.filtration (fun t x => (φ (X t x) : ℂ))
      (fun w => (generator φ (X w.1 w.2) : ℂ)) := by
  have hm := Complex.continuous_ofReal.measurable.comp hc.continuous.measurable
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc.continuous
  refine (h.evolution hc hk).complex ⟨hm.comp h.joint,
    fun t ht => hm.comp (h.adapted ht),C,?_⟩ (h.drift_rate hc hk).integrable
  intro t x
  rw [Complex.norm_real]
  exact hC _

end FengWangKac.KacProcess
