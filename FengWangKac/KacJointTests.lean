import FengWangKac.ItoIndependentTests

/-! # A common stochastic representation for independent Kac processes -/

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

abbrev JointNoise (N M : ℕ) := EuclideanSpace ℝ (Channel N ⊕ Channel M)

variable [IsFiniteMeasure Q] [IsFiniteMeasure P]

theorem Sample.tests (h : Sample W hn μ Q X) :
    Ito.Tests Q h.filtration (fun f : KacTest.space N => testPair X f.val) := by
  refine ⟨fun f => h.sound f.property,fun f g c => ?_⟩
  exact ⟨f + c • g,h.testPair_linear f.property g.property c⟩

/-- A single family supplies all the mixed quadratic terms, with the
two particle systems in orthogonal coordinate blocks. -/
structure Coupled (h : Sample W hn μ Q X) (g : Sample W' hm μ' P Z)
    (S : Ito.Space (Ω × Ξ) (JointNoise N M)) : Prop where
  maximal : Ito.MaxFamily (Q.prod P) (Ito.joint h.filtration g.filtration) S
  tests : ∀ f ∈ KacTest.space N, ∀ u ∈ KacTest.space M,
    Ito.combine (testPair X f) (testPair Z u) ∈ S

theorem Sample.couple (h : Sample W hn μ Q X) (g : Sample W' hm μ' P Z) :
    ∃ S, Coupled h g S := by
  have hi := h.tests.independent g.tests
    (fun f => h.compensated_continuous f.property.1 f.property.2)
    (fun u => g.compensated_continuous u.property.1 u.property.2)
  obtain ⟨S,hs,ht⟩ := hi.extend
  exact ⟨S,hs,fun f hf u hu => ht (⟨f,hf⟩,⟨u,hu⟩)⟩

end FengWangKac.KacProcess
