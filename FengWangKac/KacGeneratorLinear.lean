import FengWangKac.KacNoiseEnergy
import FengWangKac.ItoPredictableState
import FengWangKac.KacTestLinear

/-! # Linearity of the diffusion generator, including at collision configurations -/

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

theorem second_linear (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (c : ℝ) (V U : Configuration N) :
    second (f + c • g) V U = second f V U + c * second g V U := by
  have he : fderiv ℝ (f + c • g) = fderiv ℝ f + c • fderiv ℝ g := by
    funext W
    exact ((hf.differentiable (by simp) W).hasFDerivAt.add
      ((hg.differentiable (by simp) W).hasFDerivAt.const_smul c)).fderiv
  have ef := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) V
  have eg := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) V
  have hd := ef.hasFDerivAt.add (eg.hasFDerivAt.const_smul c)
  simp only [second,he,hd.fderiv,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem generator_linear (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (c : ℝ) (V : Configuration N) :
    generator (f + c • g) V = generator f V + c * generator g V := by
  have hd := (hf.differentiable (by simp) V).hasFDerivAt
  have he := (hg.differentiable (by simp) V).hasFDerivAt
  simp only [generator,(hd.add (he.const_smul c)).fderiv,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,second_linear hf hg,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end FengWangKac.KacProcess
