import FengWangKac.KacProcessDiffusion

/-! # Both integrated path identities for the realized process -/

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

namespace Realization
variable (h : Realization (propagator W hn) μ Q X)
include h

theorem identity : KacPathIdentity Q X kacGenerator := by
  refine ⟨fun t ht => (h.measurable t ht).aemeasurable,?_⟩
  rintro φ hc hk H hH ⟨B,hB⟩ t ht
  have he := h.martingale le_rfl ht (hH.measurable.comp (past_time X le_rfl le_rfl))
    (fun x => hB (X 0 x)) hc hk
  exact ⟨(ae_restrict_mem measurableSet_Icc).mono he.rate,he.time,he.eq⟩

theorem diffusion_identity : KacPathIdentity Q X KacDiffusion.generator := by
  refine ⟨fun t ht => (h.measurable t ht).aemeasurable,?_⟩
  rintro φ hc hk H hH ⟨B,hB⟩ t ht
  have he := h.diffusion le_rfl ht (hH.measurable.comp (past_time X le_rfl le_rfl))
    (fun x => hB (X 0 x)) hc hk
  exact ⟨(ae_restrict_mem measurableSet_Icc).mono he.rate,he.time,he.eq⟩

end Realization

end FengWangKac.KacProcess
