import FengWangKac.KacSampleFiltration

/-! # Borel measurability of the drift and diffusion columns -/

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

theorem drift_measurable : Measurable KacDiffusion.drift := by
  unfold KacDiffusion.drift
  exact (measurable_const.div (measurable_id.norm.pow_const 3)).smul measurable_id

theorem system_measurable (N : ℕ) : Measurable (systemDrift (N := N)) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_const.smul (measurable_fun_sum _ fun j _ =>
    drift_measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))

theorem noise_measurable (N : ℕ) (k : Fin 3) : Measurable (fun z => pairNoise N z k) := by
  have hc : Measurable (fun z => coulomb z (axis k)) := by
    unfold coulomb
    exact measurable_id.norm.inv.smul (measurable_const.sub
      (((continuous_id.inner (𝕜 := ℝ) continuous_const).measurable.div
        (measurable_id.norm.pow_const 2)).smul measurable_id))
  simp only [pairNoise,sigma_apply]
  exact measurable_const.smul ((Real.continuous_sqrt.measurable.comp measurable_id.norm).smul hc)

theorem column_measurable (i j : Fin N) (k : Fin 3) :
    Measurable (fun V => column V i j k) :=
  (increment i j).continuous.measurable.comp ((noise_measurable N k).comp
    ((measurable_pi_apply i).sub (measurable_pi_apply j)))

end FengWangKac.KacProcess
