import FengWangKac.KacPairReconstruction

/-! # Identification at fixed times by uniqueness of stochastic integrals -/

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

variable {B : Channel N → ℝ → Ω → ℝ} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    {I : Integrals N Ω}

theorem PairIntegrals.continuous (hi : PairIntegrals Q ℱ X B I) (r : Component N) :
    ∀ᵐ x ∂Q, ContinuousOn (fun t => pairSum I r t x) (Ici 0) := by
  filter_upwards [hi.paths] with x hx
  exact continuousOn_finset_sum _ fun j hj =>
    continuousOn_finset_sum _ fun k _ => hx r j k (Finset.mem_erase.mp hj).1.symm

theorem Coupled.pair_sum [IsFiniteMeasure Q] [IsFiniteMeasure P]
    (H : Coupled h g S) (hc : PairCost W) (hd : PairCost W')
    {U : Channel N → ℝ × (Ω × Ξ) → JointNoise N M}
    (hu : Directions (primaryPath Ξ X) (Q.prod P) S U)
    {J : Integrals N (Ω × Ξ)}
    (hi : ∀ (r : Component N) j k, r.1 ≠ j →
      (fun w => pairIntegrand (primaryPath Ξ X) r j k w • Ito.oriented U r.1 j k w,J r j k) ∈ S)
    (r : Component N) (ht : 0 ≤ t) :
    coordinatePart (primaryPath Ξ X) r t =ᵐ[Q.prod P] pairSum J r t :=
  H.maximal.1.unique (H.row_member hc hd r) (hu.sum_member hi r) ht EventuallyEq.rfl

end FengWangKac.KacProcess
