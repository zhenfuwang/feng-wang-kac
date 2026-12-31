import FengWangKac.BoltzmannHSLiIntegrability

/-! # Decay of the radial boundary terms for polynomial profiles -/

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.GaussianMode

variable {f g h x z : ℝ → ℝ} {a b c d k m p r s γ ℓ : ℝ}


def fluxPoly (γ ℓ c : ℝ) (g : ℝ → ℝ) (r : ℝ) :=
  let m := ℓ - γ ^ 2 / 4
  (γ + 2) * g r * shifted ℓ g r +
    r * (shifted ℓ g r * deriv g r - g r * deriv (shifted ℓ g) r) -
    c * r ^ 2 * g r * (2 * g r + r * deriv g r) +
    (3 / 2 - r ^ 2) * slope γ g r ^ 2 -
    2 * m * g r * slope γ g r +
    (-2 * m - γ ^ 2 / 2 + 3 / 8 + (γ ^ 2 / 2 - 3 / 4) * r ^ 2) * g r ^ 2

theorem Poly.boundary (hg : Poly g) (γ ℓ c : ℝ) : Poly (fluxPoly γ ℓ c g) := by
  let m := ℓ - γ ^ 2 / 4
  have hs := hg.shift ℓ
  have hu := hg.sl γ
  have ht := Poly.var.pow 2
  have h₁ := ((Poly.const (γ + 2)).mul hg).mul hs
  have h₂ := Poly.var.mul ((hs.mul hg.next).sub (hg.mul hs.next))
  have h₃ := (((Poly.const c).mul ht).mul hg).mul
    (((Poly.const 2).mul hg).add (Poly.var.mul hg.next))
  have h₄ := ((Poly.const (3 / 2)).sub ht).mul (hu.pow 2)
  have h₅ := ((Poly.const (2 * m)).mul hg).mul hu
  have h₆ := ((Poly.const (-2 * m - γ ^ 2 / 2 + 3 / 8)).add
    ((Poly.const (γ ^ 2 / 2 - 3 / 4)).mul ht)).mul (hg.pow 2)
  exact (((((h₁.add h₂).sub h₃).add h₄).sub h₅).add h₆)

set_option maxHeartbeats 1000000 in
theorem flux_envelope (hg : Poly g) (hr : 0 < r) (γ ℓ c : ℝ) :
    flux γ ℓ c (quadratic g) r = envelope (γ + 3) (fluxPoly γ ℓ c g) r := by
  have he := shifted_eq hg.smooth hr ℓ
  have hw := half_power hr γ 3
  norm_num at hw
  unfold flux operatorFlux greenFlux firstFlux expansionFlux hardyFlux envelope weight
  rw [hw, slope_eq hg hr, twist_deriv (hg.quad.smooth.rad ℓ) hr, he.deriv_eq]
  unfold twist
  rw [he.eq_of_nhds]
  dsimp only [quadratic, fluxPoly, drift, correction, slope]
  field_simp
  ring

theorem flux_limits (hg : Poly g) (hγ : -3 < γ) (ℓ c : ℝ) :
    Tendsto (flux γ ℓ c (quadratic g)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (flux γ ℓ c (quadratic g)) atTop (𝓝 0) := by
  have h := hg.boundary γ ℓ c
  constructor
  · apply (h.tendsto_zero (s := γ + 3) (by linarith)).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr using (flux_envelope hg hr γ ℓ c).symm
  · apply (h.tendsto_top (γ + 3)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr using
      (flux_envelope hg hr γ ℓ c).symm

end Fisher.GaussianMode
end FengWangKac.Boltzmann
