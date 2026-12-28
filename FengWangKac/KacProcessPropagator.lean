import Mathlib.MeasureTheory.Measure.Restrict

/-! # Positive measure evolution on the order interval below a reference law -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

/-- Only dominated measures are evolved. No transition out of an
individual singular starting point is required. -/
structure Propagator (ρ : Measure E) where
  act : ℝ → Measure E → Measure E
  bound : ∀ {μ}, μ ≤ ρ → ∀ {t}, 0 ≤ t → act t μ ≤ ρ
  start : ∀ {μ}, μ ≤ ρ → act 0 μ = μ
  mass : ∀ {μ}, μ ≤ ρ → ∀ {t}, 0 ≤ t → act t μ univ = μ univ
  add : ∀ {μ ν}, μ + ν ≤ ρ → ∀ {t}, 0 ≤ t → act t (μ + ν) = act t μ + act t ν
  compose : ∀ {μ}, μ ≤ ρ → ∀ {s t}, 0 ≤ s → 0 ≤ t → act t (act s μ) = act (s+t) μ

namespace Propagator
variable (P : Propagator ρ)

theorem vanish (ht : 0 ≤ t) : P.act t 0 = 0 :=
  Measure.measure_univ_eq_zero.mp (P.mass (μ := 0) bot_le ht)

theorem split (hm : μ ≤ ρ) (ht : 0 ≤ t) (ha : MeasurableSet A) :
    P.act t (μ.restrict A) + P.act t (μ.restrict Aᶜ) = P.act t μ := by
  rw [← P.add (by rwa [Measure.restrict_add_restrict_compl ha]) ht,
    Measure.restrict_add_restrict_compl ha]

end Propagator

end FengWangKac.KacProcess
