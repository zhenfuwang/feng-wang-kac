import FengWangKac.KacProcessGeneratorSplit

/-! # Product rule and the quadratic covariation of particle observables -/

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

def covariation (f g : Configuration N → ℝ) (V : Configuration N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, ∑ k,
    fderiv ℝ f V (column V i j k) * fderiv ℝ g V (column V i j k)

theorem second_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (V U : Configuration N) :
    second (fun W => f W * g W) V U =
      f V * second g V U + g V * second f V U +
      2 * (fderiv ℝ f V U * fderiv ℝ g V U) := by
  have df := hf.differentiable (by simp)
  have dg := hg.differentiable (by simp)
  have ef := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) V
  have eg := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) V
  have he : fderiv ℝ (fun W => f W * g W) =
      fun W => f W • fderiv ℝ g W + g W • fderiv ℝ f W :=
    funext fun W => fderiv_fun_mul (df W) (dg W)
  have hd := ((df V).hasFDerivAt.fun_smul eg.hasFDerivAt).fun_add
    ((dg V).hasFDerivAt.fun_smul ef.hasFDerivAt)
  simp only [second,he,hd.fderiv,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

theorem generator_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (V : Configuration N) :
    generator (fun W => f W * g W) V =
      f V * generator g V + g V * generator f V + covariation f g V := by
  rw [generator,fderiv_fun_mul (hf.differentiable (by simp) V) (hg.differentiable (by simp) V),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply]
  simp only [second_mul hf hg,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    generator,covariation]
  ring

end FengWangKac.KacProcess
