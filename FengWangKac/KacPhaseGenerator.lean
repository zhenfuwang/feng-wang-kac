import FengWangKac.KacPhaseChain

/-! # Compact real and imaginary parts of the Fourier test -/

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

def cosTest (φ : Configuration N → ℝ) := (fun y => Real.cos y - 1) ∘ φ
def sinTest (φ : Configuration N → ℝ) := Real.sin ∘ φ

theorem cos_compact (hk : HasCompactSupport φ) : HasCompactSupport (cosTest φ) :=
  hk.comp_left (g := fun y => Real.cos y - 1) (by simp)

theorem sin_compact (hk : HasCompactSupport φ) : HasCompactSupport (sinTest φ) :=
  hk.comp_left Real.sin_zero

theorem cos_smooth (hc : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (cosTest φ) :=
  hc.cos.sub contDiff_const

theorem sin_smooth (hc : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (sinTest φ) :=
  hc.sin

theorem generator_cos (hc : ContDiff ℝ ∞ φ) (V : Configuration N) :
    generator (cosTest φ) V = -Real.sin (φ V) * generator φ V +
      -Real.cos (φ V) / 2 * covariation φ φ V :=
  generator_chain hc (fun r => (Real.hasDerivAt_cos r).sub_const 1)
    (fun r => (Real.hasDerivAt_sin r).neg) V

theorem generator_sin (hc : ContDiff ℝ ∞ φ) (V : Configuration N) :
    generator (sinTest φ) V = Real.cos (φ V) * generator φ V +
      -Real.sin (φ V) / 2 * covariation φ φ V :=
  generator_chain hc Real.hasDerivAt_sin Real.hasDerivAt_cos V

end FengWangKac.KacProcess
