import FengWangKac.KacProcessFromInitial
import FengWangKac.ItoIndependentPhase

/-! # Chain rule for the particle diffusion at all configurations -/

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

variable {p q l : ℝ → ℝ}

theorem second_chain (hc : ContDiff ℝ ∞ φ) (hp : ∀ r, HasDerivAt p (q r) r)
    (hq : ∀ r, HasDerivAt q (l r) r) (V U : Configuration N) :
    second (p ∘ φ) V U = q (φ V) * second φ V U +
      l (φ V) * (fderiv ℝ φ V U * fderiv ℝ φ V U) := by
  have hd := hc.differentiable (by simp)
  have h₂ := (hc.fderiv_right (m := ∞) (by simp)).differentiable (by simp) V
  have he : fderiv ℝ (p ∘ φ) = fun W => q (φ W) • fderiv ℝ φ W :=
    funext fun W => ((hp _).comp_hasFDerivAt W (hd W).hasFDerivAt).fderiv
  have hr := ((hq _).comp_hasFDerivAt V (hd V).hasFDerivAt).fun_smul h₂.hasFDerivAt
  rw [second,he]
  change fderiv ℝ (fun W => (q ∘ φ) W • fderiv ℝ φ W) V U U = _
  rw [hr.fderiv]
  simp only [second,Function.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

theorem generator_chain (hc : ContDiff ℝ ∞ φ) (hp : ∀ r, HasDerivAt p (q r) r)
    (hq : ∀ r, HasDerivAt q (l r) r) (V : Configuration N) :
    generator (p ∘ φ) V = q (φ V) * generator φ V + l (φ V) / 2 * covariation φ φ V := by
  have hd := hc.differentiable (by simp) V
  rw [generator,((hp _).comp_hasFDerivAt V hd.hasFDerivAt).fderiv]
  simp only [second_chain hc hp hq,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum,generator,covariation]
  ring

end FengWangKac.KacProcess
