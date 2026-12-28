import FengWangKac.KacWindowRank
import FengWangKac.ItoAuxiliaryBasis

/-! # A full orthonormal noise representation of the Kac rows -/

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

abbrev auxSize (N : ℕ) := Fintype.card (Channel N) + 1

structure Directions (X : ℝ → Ω → Configuration N) (Q : Measure Ω)
    (S : Ito.Space Ω (JointNoise N M)) (U : Channel N → ℝ × Ω → JointNoise N M) : Prop where
  attained : ∀ i, Ito.Attained S (U i)
  orthonormal : Ito.OrthonormalField Q U
  recover : ∀ w r, ∑ i, coefficient X r i w • U i w = Ito.leftBlock (Channel M) (rowField X r w)

variable {hm' : 0 < auxSize N} {R' : RadialWeight (auxSize N)}
    {ν' : Measure (Configuration (auxSize N))} {Y' : ℝ → Ξ → Configuration (auxSize N)}
    {h : Sample W hn μ Q X} {g : Sample R' hm' ν' P Y'}
    {S : Ito.Space (Ω × Ξ) (JointNoise N (auxSize N))}

theorem Coupled.directions [IsFiniteMeasure Q] [IsFiniteMeasure P] (H : Coupled h g S)
    (hc : PairCost W) (hd : PairCost R') :
    ∃ U, Directions (primaryPath Ξ X) (Q.prod P) S U := by
  obtain ⟨U,hu,ho,he⟩ := Ito.complete_from_rows H.maximal
    (fun w r => rowField (primaryPath Ξ X) r w)
    (fun w => auxRow (Ito.state (auxiliaryPath Ω Y') w))
    (H.first_rows hc hd) (fun k => H.second_rows hc hd (k.castSucc,0))
    (fun T _ => g.window_rank Q T)
  exact ⟨U,hu,ho,he⟩

end FengWangKac.KacProcess
