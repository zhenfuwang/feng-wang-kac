import FengWangKac.KacProcessPowers

/-! # Cancellation of the first-order terms in centered fourth moments -/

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

def squareRate (φ : Configuration N → ℝ) (c : ℝ) (V : Configuration N) : ℝ :=
  generator (fun w => φ w ^ 2) V - 2 * c * generator φ V

def fourthRate (φ : Configuration N → ℝ) (c : ℝ) (V : Configuration N) : ℝ :=
  (φ V - c) ^ 2 * (6 * generator (fun w => φ w ^ 2) V -
    (8 * φ V + 4 * c) * generator φ V)

theorem center_fourth (hc : ContDiff ℝ ∞ φ) (c : ℝ) (V : Configuration N) :
    generator (fun w => φ w ^ 4) V + generator (fun w => φ w ^ 3) V * c * (-4) +
      generator (fun w => φ w ^ 2) V * c ^ 2 * 6 + generator φ V * c ^ 3 * (-4)
        = fourthRate φ c V := by
  rw [generator_fourth hc,generator_cube hc,fourthRate]
  ring

theorem fourth_increment (y z : ℝ) :
    (y ^ 4 + y ^ 3 * z * (-4) + y ^ 2 * z ^ 2 * 6 + y * z ^ 3 * (-4)) -
      (z ^ 4 + z ^ 3 * z * (-4) + z ^ 2 * z ^ 2 * 6 + z * z ^ 3 * (-4)) =
      (y - z) ^ 4 := by ring

end FengWangKac.KacProcess
