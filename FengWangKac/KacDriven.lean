import FengWangKac.KacPathEquation
import FengWangKac.KacBrownian

/-! # The conservative Kac system driven by antisymmetric standard Brownian motions -/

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

/-- A solution driven by a family of independent Brownian coordinates.
Only upper-triangular channels are used. The lower-triangular drivers
are their negatives, as encoded by `Ito.oriented`. -/
structure Driven (Q : Measure Ω) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
    (X : ℝ → Ω → Configuration N) (B : Channel N → ℝ → Ω → ℝ) : Prop where
  brownian : Ito.Brownian Q ℱ B
  adapted : ∀ t, 0 ≤ t → Measurable[ℱ t] (X t)
  continuous : ∀ x, Continuous (fun t => X t x)
  equation : ∃ I, PairIntegrals Q ℱ X B I ∧ ∀ᵐ x ∂Q, PathEquation X I x

theorem Coupled.driven [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (H : Coupled h g S) (hc : PairCost W) (hd : PairCost R') :
    ∃ B, Driven (Q.prod P) (Ito.joint h.filtration g.filtration) (primaryPath Ξ X) B := by
  obtain ⟨U,B,hu,hb,hp⟩ := H.brownian hc hd
  obtain ⟨I,hi,hm⟩ := H.pair_integrals hc hu.orthonormal.unit hp
  refine ⟨B,hb,fun _ ht => h.primary_adapted g ht,fun x => h.continuous x.1,I,hi,?_⟩
  exact h.equation hc hi.continuous fun r _ ht => H.pair_sum hc hd hu hm r ht

end FengWangKac.KacProcess
