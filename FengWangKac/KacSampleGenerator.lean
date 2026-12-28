import FengWangKac.KacSampleCoefficient

/-! # Measurability and radial integrability of the diffusion generator -/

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

theorem linear_measurable (hc : ContDiff ℝ ∞ φ)
    {P : Configuration N → Configuration N} (hp : Measurable P) :
    Measurable (fun V => fderiv ℝ φ V (P V)) := by
  have hh : Continuous (fun z : Configuration N × Configuration N => fderiv ℝ φ z.1 z.2) :=
    ((hc.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  exact hh.measurable.comp (measurable_id.prodMk hp)

theorem second_measurable (hc : ContDiff ℝ ∞ φ)
    {P : Configuration N → Configuration N} (hp : Measurable P) :
    Measurable (fun V => second φ V (P V)) := by
  have hd := (hc.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have hh : Continuous (fun z : Configuration N × Configuration N => second φ z.1 z.2) :=
    ((hd.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  exact hh.measurable.comp (measurable_id.prodMk hp)

theorem generator_measurable (hc : ContDiff ℝ ∞ φ) : Measurable (generator φ) := by
  unfold generator
  exact (linear_measurable hc (system_measurable N)).add (measurable_const.mul
    (measurable_fun_sum _ fun i _ => measurable_fun_sum _ fun j _ =>
      measurable_fun_sum _ fun k _ => second_measurable hc (column_measurable i j k)))

theorem diffusion_integrable (W : RadialWeight N)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) : Integrable (generator φ) W.law := by
  have hi : Integrable (kacGenerator φ) W.law := W.generator_integrable ⟨φ,hc,hk⟩
  exact hi.congr (W.law_ac.ae_le (generator_eq_ae hc).symm)

end FengWangKac.KacProcess
