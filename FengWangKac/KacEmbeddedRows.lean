import FengWangKac.ItoStateField
import FengWangKac.KacLiftedState

/-! # Embedded predictable rows of the primary and auxiliary dynamics -/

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
variable {h : Sample W hn μ Q X} {g : Sample W' hm μ' P Z}
    {S : Ito.Space (Ω × Ξ) (JointNoise N M)}

def rowField (X : ℝ → Ω → Configuration N) (r : Component N) (w : ℝ × Ω) :=
  noiseRow (Ito.state X w) r

def coordinatePart (X : ℝ → Ω → Configuration N) (r : Component N) :=
  martingalePart (entry r.1 r.2) X

variable [IsFiniteMeasure Q] [IsFiniteMeasure P]

theorem Coupled.row_member (H : Coupled h g S) (hc : PairCost W) (hd : PairCost W')
    (r : Component N) :
    (Ito.leftBlock (Channel M) ∘ rowField (primaryPath Ξ X) r,
      coordinatePart (primaryPath Ξ X) r) ∈ S :=
  H.maximal.state_field (J := Ito.leftBlock (Channel M)) (h.primary_state g)
    (row_measurable r) (H.primary hc hd (entry r.1 r.2))

theorem Coupled.first_rows (H : Coupled h g S) (hc : PairCost W) (hd : PairCost W')
    (r : Component N) :
    Ito.Embedded (Ito.joint h.filtration g.filtration) S (Ito.leftBlock (Channel M))
      (rowField (primaryPath Ξ X) r) :=
  ⟨(row_measurable r).comp (h.primary_state g),_,H.row_member hc hd r⟩

theorem Coupled.second_rows (H : Coupled h g S) (hc : PairCost W) (hd : PairCost W')
    (r : Component M) :
    Ito.Embedded (Ito.joint h.filtration g.filtration) S (Ito.rightBlock (Channel N))
      (rowField (auxiliaryPath Ω Z) r) :=
  ⟨(row_measurable r).comp (h.auxiliary_state g),fun t x => coordinatePart Z r t x.2,
    H.maximal.state_field (J := Ito.rightBlock (Channel N)) (h.auxiliary_state g)
      (row_measurable r) (H.auxiliary hc hd (entry r.1 r.2))⟩

end FengWangKac.KacProcess
