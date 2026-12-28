import FengWangKac.SharpBorelPower

/-! # Finiteness and exact value of the marginal Kullback-Leibler divergence -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}

open InformationTheory

variable [IsProbabilityMeasure μ] {R : Block E n → ℝ} {P : Measure (Block E n)}
    [IsProbabilityMeasure P]

theorem block_divergence (hr : Measurable R) (hn : 0 ≤ᵐ[iid μ n] R)
    (he : P = weighted (iid μ n) R) (hp : 1 < p)
    (hb : Integrable (fun x => R x ^ p) (iid μ n)) (hk : k ≤ n) :
    klDiv (project hk P) (iid μ k) ≠ ∞ ∧
      (klDiv (project hk P) (iid μ k)).toReal = entropy μ hk R := by
  have hi := (mass hr hn he).1
  have hm := marginal_measurable (μ := μ) hr hk
  have hs := marginal_nonneg hn hk
  exact divergence hm hs (marginal_integrable hi hk)
    (integrable_entropy hm hs hp (marginal_power hr hn hi hp.le hb hk))
    (project_eq hn hi he hk)

end FengWangKac.Sharp.Borel
