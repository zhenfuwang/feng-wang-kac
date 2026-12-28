import FengWangKac.KacSamplePath

/-! # Natural filtrations and joint measurability of the clipped process -/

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

namespace Sample

variable (h : Sample W hn μ Q X)

def filtration (h : Sample W hn μ Q X) :
    Filtration ℝ (inferInstance : MeasurableSpace Ω) where
  seq := past X
  mono' := fun _ _ => past_mono X
  le' := past_le h.process.measurable

theorem adapted (ht : 0 ≤ t) : Measurable[h.filtration t] (X t) :=
  past_time X ht le_rfl

theorem clipped (ht : 0 ≤ t) :
    Measurable[(borel ℝ).prod (h.filtration t)]
      (fun w : ℝ × Ω => X (Ito.clip 0 t w.1) w.2) := by
  have hc : Continuous (Ito.clip 0 t) := by unfold Ito.clip; fun_prop
  exact measurable_uncurry_of_continuous_of_measurable
    (m := h.filtration t) (u := fun r => X (Ito.clip 0 t r)) (fun x => (h.continuous x).comp hc)
    (fun r => past_time X (Ito.clip_mem ht r).1 (Ito.clip_mem ht r).2)

end Sample

end FengWangKac.KacProcess
