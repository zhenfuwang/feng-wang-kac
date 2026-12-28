import FengWangKac.KacCompensatedLinear

/-! # The particle martingale problem supplies compatible noise fields -/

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

/-- The noise gradient and the compensated observable of a test. -/
def testPair (X : ℝ → Ω → Configuration N) (φ : Configuration N → ℝ) : Ito.Pair Ω (Noise N) :=
  (fun w => noiseGradient φ (X w.1 w.2),martingalePart φ X)

namespace Sample

variable [IsFiniteMeasure Q] (h : Sample W hn μ Q X)
include h

theorem sound (hf : f ∈ KacTest.space N) : Ito.Sound Q h.filtration (testPair X f) :=
  ⟨⟨(noiseGradient_measurable hf.1).comp h.joint,h.noise_integrable hf.1 hf.2⟩,
    h.part_process hf,h.phase_noise hf.1 hf.2⟩

omit [IsFiniteMeasure Q] in
theorem predictable : Measurable[Ito.predictable h.filtration] (Ito.state X) :=
  Ito.predictable_state (fun _ => h.adapted) h.continuous

theorem testPair_linear (hf : f ∈ KacTest.space N) (hg : g ∈ KacTest.space N) (c : ℝ) :
    (testPair X (f + c • g)).1 = (testPair X f + c • testPair X g).1 ∧
      ∀ t, 0 ≤ t → (testPair X (f + c • g)).2 t =ᵐ[Q] (testPair X f + c • testPair X g).2 t :=
  ⟨funext fun _ => noiseGradient_linear hf.1 hg.1 c _,fun _ ht => h.part_linear hf hg c ht⟩

end Sample

end FengWangKac.KacProcess
