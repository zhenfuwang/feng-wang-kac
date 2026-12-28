import FengWangKac.KacNoiseDirections
import FengWangKac.ItoBrownianIndependence

/-! # Continuous Brownian motions with the prescribed Kac diffusion directions -/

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
variable {M : ℕ} {hm : 0 < M} {W' : RadialWeight M} {μ' : Measure (Configuration M)}
  {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} {Z : ℝ → Ξ → Configuration M}
variable {hm' : 0 < auxSize N} {R' : RadialWeight (auxSize N)}
    {ν' : Measure (Configuration (auxSize N))} {Y' : ℝ → Ξ → Configuration (auxSize N)}
    {h : Sample W hn μ Q X} {g : Sample R' hm' ν' P Y'}
    {S : Ito.Space (Ω × Ξ) (JointNoise N (auxSize N))}

theorem Coupled.brownian [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (H : Coupled h g S) (hc : PairCost W) (hd : PairCost R') :
    ∃ U B, Directions (primaryPath Ξ X) (Q.prod P) S U ∧
      Ito.Brownian (Q.prod P) (Ito.joint h.filtration g.filtration) B ∧
      ∀ i, (U i,B i) ∈ S := by
  obtain ⟨U,hu⟩ := H.directions hc hd
  obtain ⟨B,hb,hi⟩ := H.maximal.brownian hu.attained hu.orthonormal
  exact ⟨U,B,hu,hb,hi⟩

end FengWangKac.KacProcess
