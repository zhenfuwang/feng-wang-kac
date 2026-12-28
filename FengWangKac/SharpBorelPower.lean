import FengWangKac.SharpBorelProjectedLaw
import Mathlib.Analysis.Convex.Integral

/-! # Jensen control of the marginal power and entropy -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}

variable [IsProbabilityMeasure μ] {R : Block E n → ℝ}

theorem marginal_power (hr : Measurable R) (hn : 0 ≤ᵐ[iid μ n] R)
    (hi : Integrable R (iid μ n)) (hp : 1 ≤ p)
    (hb : Integrable (fun x => R x ^ p) (iid μ n)) (hk : k ≤ n) :
    Integrable (fun x => marginal μ hk R x ^ p) (iid μ k) := by
  have ha := append_preserving μ hk
  have hj := (ha.integrable_comp_of_integrable hi).prod_right_ae
  have hs := ha.integrable_comp_of_integrable hb
  have hm := marginal_measurable (μ := μ) hr hk
  refine hs.integral_prod_left.mono' (hm.pow_const p).aestronglyMeasurable ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (ha.quasiMeasurePreserving.ae hn),
    hj,hs.prod_right_ae,marginal_nonneg hn hk] with x hx hy hz hx'
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx' p)]
  exact (convexOn_rpow hp).map_integral_le
    (Real.continuous_rpow_const (zero_le_one.trans hp)).continuousOn isClosed_Ici hx hy hz

end FengWangKac.Sharp.Borel
