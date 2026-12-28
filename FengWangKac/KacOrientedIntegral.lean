import FengWangKac.KacOrientedNoise
import FengWangKac.KacPairFourth

/-! # Continuous Itô integration against the signed pair motions -/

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

variable {U : Channel N → ℝ × (Ω × Ξ) → JointNoise N M}
    {B : Channel N → ℝ → Ω × Ξ → ℝ}

theorem Coupled.pair_integral [IsFiniteMeasure Q] [IsProbabilityMeasure P]
    (H : Coupled h g S) (hc : PairCost W)
    (hu : ∀ a, Ito.UnitField (Q.prod P) (U a)) (hp : ∀ a, (U a,B a) ∈ S)
    (r : Component N) (hne : r.1 ≠ j) (k : Fin 3) :
    ∃ L, (fun w => pairIntegrand (primaryPath Ξ X) r j k w • Ito.oriented U r.1 j k w,L) ∈ S ∧
      Ito.Integrates (Q.prod P) (Ito.joint h.filtration g.filtration)
        (Ito.oriented B r.1 j k) (pairIntegrand (primaryPath Ξ X) r j k) L ∧
      ∀ᵐ x ∂Q.prod P, ContinuousOn (fun t => L t x) (Ici 0) := by
  have hf := h.pair_predictable g r j k
  have hi := h.pair_fourth g hc r hne k
  exact H.maximal.continuous_integral (Ito.oriented_member hp r.1 j k)
    (Ito.oriented_unit hu hne k) hf (hi.finite (Ito.measurable_of_predictable hf)) hi

end FengWangKac.KacProcess
