import FengWangKac.SharpPairRetain
import FengWangKac.SharpPairCentered
import FengWangKac.SharpPairCover

/-!
# Quantitative control of all ordinary-label probes
-/

noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace FengWangKac.Sharp.Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {a : α → ℝ} {b : α × α → ℝ} {m A θ : ℝ}

variable {h : α × α → ℝ} {L : ℝ}
namespace Probe

theorem effective (p : Probe a b h L) (d : Data μ a b m A θ) :
    m^2 * (∫ z, excess a b h z ∂μ.prod μ) * L^θ ≤ 16000000*A^4 := by
  let K := cutoff A
  let U := heavy μ h K m
  have hU : MeasurableSet U := p.meas_heavy μ K m
  have hK : 1 ≤ K := cutoff_ge d.budget
  have hk := zero_lt_one.trans_le hK
  have he : (Uᶜ ×ˢ Uᶜ).indicator (excess a b h) = excess a b (retain U h) := by
    funext z
    by_cases hz : z ∈ Uᶜ ×ˢ Uᶜ
    · simp only [indicator_of_mem hz,excess,retain]
    simp [hz,excess,retain]
  have hc := cover hU (p.integrable d) (ae_of_all _ p.pos) (p.swap d)
  rw [← integral_indicator (hU.compl.prod hU.compl),he] at hc
  have hp := p.retain_probe hU
  have hr := hp.centered d hK (p.retain_rows d.count hk)
  have hu := p.retain_size (m := m) (μ := μ) hU
  have ha := d.positive
  have h₁ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (show 0 ≤ 7*A by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hp.size_nonneg μ m) hu d.exponent.1.le)
    (show 0 ≤ A*√K by positivity)
  apply absorb (p.size_nonneg μ m) (mul_nonneg d.count.le measureReal_nonneg)
    d.budget d.exponent p.scale (p.heavy_size d.count K) (p.size_le d)
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg m),hr,h₁,h₂,p.row_cost d hU]

end Probe
end FengWangKac.Sharp.Pair
