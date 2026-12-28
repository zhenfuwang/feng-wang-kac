import FengWangKac.KacPhaseComplex

/-! # Everywhere continuous representatives with exact pathwise conservation -/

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

structure Sample (W : RadialWeight N) (hn : 0 < N) (μ : Measure (Configuration N))
    (Q : Measure Ω) (X : ℝ → Ω → Configuration N) : Prop where
  process : Realization (propagator W hn) μ Q X
  continuous : ∀ x, Continuous (fun t => X t x)
  before : ∀ t, t ≤ 0 → X t = X 0
  invariant : ∀ x t, momentumEnergy (X t x) = momentumEnergy (X 0 x)

namespace Sample

variable (h : Sample W hn μ Q X)
include h

theorem measurable (t : ℝ) : Measurable (X t) := by
  rcases le_total 0 t with ht|ht
  · exact h.process.measurable t ht
  rw [h.before t ht]
  exact h.process.measurable _ le_rfl

theorem joint : Measurable (Function.uncurry X) :=
  measurable_uncurry_of_continuous_of_measurable h.continuous h.measurable

theorem energy_eq (x : Ω) (t : ℝ) : energy (X t x) = energy (X 0 x) := by
  rw [energy_eq_momentumEnergy,energy_eq_momentumEnergy,h.invariant]

theorem conservative : Conservative Q X :=
  ae_of_all _ fun x => ⟨(h.continuous x).continuousOn,fun t _ => h.invariant x t⟩

end Sample

end FengWangKac.KacProcess
