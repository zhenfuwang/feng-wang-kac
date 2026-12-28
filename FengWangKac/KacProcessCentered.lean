import FengWangKac.KacProcessIncrement
import FengWangKac.KacProcessPowerBalance

/-! # Exact expectation balances for centered second and fourth moments -/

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

namespace Realization

variable (h : Realization (propagator W hn) μ Q X)
include h

theorem square_balance (hs : 0 ≤ s) (hst : s ≤ t)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Balance Q s t (fun _ => 0) (fun x => (φ (X t x) - φ (X s x)) ^ 2)
      (fun r x => squareRate φ (φ (X s x)) (X r x)) := by
  have a := h.power_balance hs hst hc hk 2 0 (by decide)
  have b := h.power_balance hs hst hc hk 1 1 (by decide)
  refine (a.add (b.mul (-2)) hst).increment hst ?_ ?_
  · intro x
    ring
  intro r x
  simp only [squareRate,pow_one,pow_zero,mul_one]
  ring

theorem fourth_balance (hs : 0 ≤ s) (hst : s ≤ t)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Balance Q s t (fun _ => 0) (fun x => (φ (X t x) - φ (X s x)) ^ 4)
      (fun r x => fourthRate φ (φ (X s x)) (X r x)) := by
  have a := h.power_balance hs hst hc hk 4 0 (by decide)
  have b := h.power_balance hs hst hc hk 3 1 (by decide)
  have d := h.power_balance hs hst hc hk 2 2 (by decide)
  have e := h.power_balance hs hst hc hk 1 3 (by decide)
  refine (((a.add (b.mul (-4)) hst).add (d.mul 6) hst).add (e.mul (-4)) hst).increment hst ?_ ?_
  · intro x
    simp only [pow_zero,mul_one,pow_one]
    exact fourth_increment _ _
  intro r x
  simp only [pow_zero,mul_one,pow_one]
  exact center_fourth hc _ _

end Realization

end FengWangKac.KacProcess
