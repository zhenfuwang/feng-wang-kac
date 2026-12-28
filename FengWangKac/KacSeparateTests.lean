import FengWangKac.KacParticleRow

/-! # Separating the first and second compensated systems -/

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

variable [IsFiniteMeasure Q] [IsFiniteMeasure P]

theorem Coupled.primary (H : Coupled h g S) (hc : PairCost W) (hd : PairCost W')
    (L : Configuration N →L[ℝ] ℝ) :
    (fun w => Ito.leftBlock (Channel M) (noiseGradient L (X w.1 w.2.1)),
      fun t x => martingalePart L X t x.1) ∈ S := by
  have he := H.linear hc hd L 0
  rw [testPair_zero] at he
  simp only [Ito.combine,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,add_zero] at he
  exact he

theorem Coupled.auxiliary (H : Coupled h g S) (hc : PairCost W) (hd : PairCost W')
    (L : Configuration M →L[ℝ] ℝ) :
    (fun w => Ito.rightBlock (Channel N) (noiseGradient L (Z w.1 w.2.2)),
      fun t x => martingalePart L Z t x.2) ∈ S := by
  have he := H.linear hc hd 0 L
  rw [testPair_zero] at he
  simp only [Ito.combine,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,zero_add] at he
  exact he

end FengWangKac.KacProcess
