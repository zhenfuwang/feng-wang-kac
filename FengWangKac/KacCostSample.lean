import FengWangKac.KacGaussianCost
import FengWangKac.KacJointTests
import FengWangKac.KacSampleSelection

/-! # Conservative particle samples with finite singular costs -/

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

theorem sample_with_cost {p : Velocity → ℝ} (hn : 0 < N) (hp : InitialDensity a p) :
    ∃ (W : RadialWeight N) (Q : Measure (Answers (Configuration N)))
        (X : ℝ → Answers (Configuration N) → Configuration N),
      IsProbabilityMeasure Q ∧ Packet W (tensorDensity p) ∧ PairCost W ∧
      Sample W hn (law (tensorDensity p)) Q X := by
  obtain ⟨W,hw,hc⟩ := packet_with_cost hp N
  obtain ⟨Q,X,hQ,h,hp'⟩ := continuous_process hn hw.law_le
  obtain ⟨Y,hy,_⟩ := select_paths h hp'
  refine ⟨W,Q,Y,⟨?_⟩,hw,hc,hy⟩
  have hd : PositiveDensity p := ⟨hp.pos,hp.mass⟩
  rw [hQ,hd.tensor_law,measure_univ]

theorem Sample.local_cost [IsFiniteMeasure Q] (h : Sample W hn μ Q X)
    (hc : PairCost W) (hne : i ≠ j) :
    Ito.Local Q (fun w => cost (X w.1 w.2 i - X w.1 w.2 j)) :=
  h.local_integrable
    (show Measurable (fun V : Configuration N => cost (V i - V j)) from
      cost_measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))) (hc hne)

end FengWangKac.KacProcess
