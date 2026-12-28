import FengWangKac.KacAuxiliaryRank
import FengWangKac.KacRowEnergy

/-! # Transporting the auxiliary rank condition to the product filtration -/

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

theorem auxiliary_ae [IsFiniteMeasure Q] [IsFiniteMeasure P] {p : ℝ × Ξ → Prop} {T : ℝ}
    (hp : ∀ᵐ w ∂Ito.window P 0 T, p w) :
    ∀ᵐ w ∂Ito.window (Q.prod P) 0 T, p (w.1,w.2.2) := by
  have he : ∀ᵐ w ∂(Ito.window P 0 T).prod Q, p w.1 :=
    Measure.quasiMeasurePreserving_fst.ae hp
  have hi := (measurePreserving_prodAssoc (volume.restrict (Set.Ioc (0 : ℝ) T))
    P Q).symm.quasiMeasurePreserving.ae he
  exact (Ito.swap_window Q P 0 T).quasiMeasurePreserving.ae hi

variable {d : ℕ} {hd : 0 < d+1} {W'' : RadialWeight (d+1)}
    {ν' : Measure (Configuration (d+1))} {Y' : ℝ → Ξ → Configuration (d+1)}

theorem Sample.window_rank [IsFiniteMeasure P]
    (g : Sample W'' hd ν' P Y') (Q : Measure Ω) [IsFiniteMeasure Q] (T : ℝ) :
    ∀ᵐ w ∂Ito.window (Q.prod P) 0 T,
      LinearIndependent ℝ (auxRow (Ito.state (auxiliaryPath Ω Y') w)) := by
  filter_upwards [Ito.state_ae (auxiliaryPath Ω Y') (Q.prod P) T,
    auxiliary_ae (Q := Q) (g.window_volume aux_rank T)] with w hw hr
  rw [hw]
  exact hr

end FengWangKac.KacProcess
