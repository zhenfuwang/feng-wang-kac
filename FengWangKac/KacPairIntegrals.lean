import FengWangKac.KacOrientedIntegral

/-! # A simultaneous choice of all ordered-pair stochastic integrals -/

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

abbrev Integrals (N : ℕ) (Ω : Type*) := Component N → Fin N → Fin 3 → ℝ → Ω → ℝ

structure PairIntegrals (Q : Measure Ω) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
    (X : ℝ → Ω → Configuration N) (B : Channel N → ℝ → Ω → ℝ)
    (I : Integrals N Ω) : Prop where
  integrates : ∀ (r : Component N) j k, r.1 ≠ j → Ito.Integrates Q ℱ (Ito.oriented B r.1 j k)
    (pairIntegrand X r j k) (I r j k)
  paths : ∀ᵐ x ∂Q, ∀ (r : Component N) j k, r.1 ≠ j → ContinuousOn (fun t => I r j k t x) (Ici 0)

variable {U : Channel N → ℝ × (Ω × Ξ) → JointNoise N M}
    {B : Channel N → ℝ → Ω × Ξ → ℝ}

theorem Coupled.pair_integrals [IsFiniteMeasure Q] [IsProbabilityMeasure P]
    (H : Coupled h g S) (hc : PairCost W)
    (hu : ∀ a, Ito.UnitField (Q.prod P) (U a)) (hp : ∀ a, (U a,B a) ∈ S) :
    ∃ I, PairIntegrals (Q.prod P) (Ito.joint h.filtration g.filtration) (primaryPath Ξ X) B I ∧
      ∀ (r : Component N) j k, r.1 ≠ j →
        (fun w => pairIntegrand (primaryPath Ξ X) r j k w • Ito.oriented U r.1 j k w,I r j k) ∈ S := by
  choose! I hi using fun (r : Component N) j k (hne : r.1 ≠ j) =>
    H.pair_integral hc hu hp r hne k
  refine ⟨I,⟨fun r j k hne => (hi r j k hne).2.1,?_⟩,fun r j k hne => (hi r j k hne).1⟩
  refine ae_all_iff.mpr fun r => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
  by_cases he : r.1 = j
  · exact ae_of_all _ fun _ hne => (hne he).elim
  exact ((hi r j k he).2.2).mono fun _ hx _ => hx

end FengWangKac.KacProcess
