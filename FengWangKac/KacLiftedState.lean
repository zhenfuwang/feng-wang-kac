import FengWangKac.KacSeparateTests

/-! # Predictable particle states on the independent product space -/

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

abbrev primaryPath (Ξ : Type*) (X : ℝ → Ω → Configuration N) :=
  fun t (x : Ω × Ξ) => X t x.1

abbrev auxiliaryPath (Ω : Type*) (Z : ℝ → Ξ → Configuration M) :=
  fun t (x : Ω × Ξ) => Z t x.2

theorem Sample.primary_adapted (h : Sample W hn μ Q X) (g : Sample W' hm μ' P Z)
    (ht : 0 ≤ t) :
    Measurable[Ito.joint h.filtration g.filtration t] (primaryPath Ξ X t) :=
  (h.adapted ht).comp (@measurable_fst Ω Ξ (h.filtration t) (g.filtration t))

theorem Sample.auxiliary_adapted (h : Sample W hn μ Q X) (g : Sample W' hm μ' P Z)
    (ht : 0 ≤ t) :
    Measurable[Ito.joint h.filtration g.filtration t] (auxiliaryPath Ω Z t) :=
  (g.adapted ht).comp (@measurable_snd Ω Ξ (h.filtration t) (g.filtration t))

theorem Sample.primary_state (h : Sample W hn μ Q X) (g : Sample W' hm μ' P Z) :
    Measurable[Ito.predictable (Ito.joint h.filtration g.filtration)]
      (Ito.state (primaryPath Ξ X)) :=
  Ito.predictable_state (fun _ => h.primary_adapted g) (fun x => h.continuous x.1)

theorem Sample.auxiliary_state (h : Sample W hn μ Q X) (g : Sample W' hm μ' P Z) :
    Measurable[Ito.predictable (Ito.joint h.filtration g.filtration)]
      (Ito.state (auxiliaryPath Ω Z)) :=
  Ito.predictable_state (fun _ => h.auxiliary_adapted g) (fun x => g.continuous x.2)

end FengWangKac.KacProcess
