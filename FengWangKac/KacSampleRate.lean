import FengWangKac.KacSampleGenerator

/-! # Local time integrability under domination by a radial law -/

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

include h in
theorem local_integrable [IsFiniteMeasure Q] (hm : Measurable f) (hi : Integrable f W.law) :
    Ito.Local Q (fun w => f (X w.1 w.2)) := by
  intro T _
  have he : Measurable (fun w : ℝ × Ω => f (X w.1 w.2)) := hm.comp h.joint
  refine (integrable_prod_iff he.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact h.process.comp_int hr.1.le hi
  have hj := he.norm.stronglyMeasurable.integral_prod_right' (ν := Q)
  refine (integrable_const (∫ V, ‖f V‖ ∂W.law)).mono' hj.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact h.process.integral_norm_le hr.1.le hi

theorem rate [IsFiniteMeasure Q] (hm : Measurable f) (hi : Integrable f W.law) :
    Ito.Rate Q h.filtration (fun w => f (X w.1 w.2)) :=
  ⟨hm.comp h.joint,fun _ ht => hm.comp (h.clipped ht),h.local_integrable hm hi⟩

theorem drift_rate [IsFiniteMeasure Q] (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Ito.Rate Q h.filtration (fun w => generator φ (X w.1 w.2)) :=
  h.rate (generator_measurable hc) (diffusion_integrable W hc hk)

end Sample

end FengWangKac.KacProcess
