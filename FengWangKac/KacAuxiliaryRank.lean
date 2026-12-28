import FengWangKac.KacAuxiliaryColumns

/-! # Full row rank for volume-almost every auxiliary configuration -/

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

theorem aux_rank {d : ℕ} :
    ∀ᵐ V : Configuration (d+1) ∂volume, LinearIndependent ℝ (auxRow V) := by
  have he := ae_all_iff.mpr (fun i : Fin d =>
    ae_off_diagonal (Nat.succ_pos d) (show i.castSucc ≠ Fin.last d from
      (show i.castSucc < Fin.last d from i.isLt).ne))
  filter_upwards [he] with V hV
  exact aux_independent V hV

theorem Sample.window_volume [IsFiniteMeasure Q] (h : Sample W hn μ Q X)
    {p : Configuration N → Prop} (hp : ∀ᵐ V ∂volume, p V) (T : ℝ) :
    ∀ᵐ w ∂Ito.window Q 0 T, p (X w.1 w.2) := by
  obtain ⟨A,ha,hm,hq⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have he : ∀ᵐ w ∂Ito.window Q 0 T, X w.1 w.2 ∉ A := by
    apply (Measure.ae_prod_iff_ae_ae (h.joint hm.compl)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hf : Measure.QuasiMeasurePreserving (X r) Q volume :=
      ⟨h.measurable r,h.process.ac hr.1.le⟩
    exact hf.ae (ae_iff.mpr (show volume {x | ¬x ∉ A} = 0 by simpa using hq))
  filter_upwards [he] with w hw
  exact by_contra fun he => hw (ha he)

end FengWangKac.KacProcess
