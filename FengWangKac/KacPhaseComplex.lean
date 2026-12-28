import FengWangKac.KacPhaseGenerator

/-! # Complex generator symbol for smooth particle observations -/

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

def symbol (φ : Configuration N → ℝ) (V : Configuration N) : ℂ :=
  (generator (cosTest φ) V : ℂ) + (generator (sinTest φ) V : ℂ) * Complex.I

theorem phase_parts (φ : Configuration N → ℝ) (V : Configuration N) :
    Ito.phase (φ V) = 1 + ((cosTest φ V : ℂ) + (sinTest φ V : ℂ) * Complex.I) := by
  rw [Ito.phase_parts,cosTest,sinTest,Function.comp_apply,Function.comp_apply]
  push_cast
  ring

theorem symbol_eq (hc : ContDiff ℝ ∞ φ) (V : Configuration N) :
    symbol φ V = Ito.phase (φ V) * Complex.I * (generator φ V : ℂ) +
      Ito.phase (φ V) * (-(covariation φ φ V : ℂ) / 2) := by
  rw [symbol,generator_cos hc,generator_sin hc,Ito.phase_parts,
    add_mul (Real.cos (φ V) : ℂ) _ Complex.I,
    mul_assoc (Real.sin (φ V) : ℂ),Complex.I_mul_I]
  push_cast
  ring

end FengWangKac.KacProcess
