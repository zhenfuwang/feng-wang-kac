import FengWangKac.BoltzmannHSLiPolynomial

/-! # Regular radial profiles with a quadratic zero -/

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.GaussianMode

variable {f g h x z : ℝ → ℝ} {a b c d k m p r s γ ℓ : ℝ}


def quadratic (g : ℝ → ℝ) (r : ℝ) := r ^ 2 * g r

def shifted (ℓ : ℝ) (g : ℝ → ℝ) (r : ℝ) :=
  (ℓ - 6 + 2 * r ^ 2) * g r + (r ^ 3 - 6 * r) * deriv g r -
    r ^ 2 * deriv (deriv g) r

def slope (γ : ℝ) (g : ℝ → ℝ) (r : ℝ) := (γ / 2 + 2) * g r + r * deriv g r

theorem Poly.quad (hg : Poly g) : Poly (quadratic g) := (Poly.var.pow 2).mul hg

theorem Poly.shift (hg : Poly g) (ℓ : ℝ) : Poly (shifted ℓ g) :=
  ((((Poly.const (ℓ - 6)).add ((Poly.const 2).mul (Poly.var.pow 2))).mul hg).add
    (((Poly.var.pow 3).sub ((Poly.const 6).mul Poly.var)).mul hg.next)).sub
    ((Poly.var.pow 2).mul hg.next.next)

theorem Poly.sl (hg : Poly g) (γ : ℝ) : Poly (slope γ g) :=
  ((Poly.const (γ / 2 + 2)).mul hg).add (Poly.var.mul hg.next)

theorem quadratic_deriv (hg : Smooth g) (hr : 0 < r) :
    deriv (quadratic g) r = 2 * r * g r + r ^ 2 * deriv g r := by
  unfold quadratic
  rw [(((hasDerivAt_id' r).fun_pow 2).fun_mul (hg.has hr)).deriv]
  norm_num

theorem quadratic_deriv_two (hg : Smooth g) (hr : 0 < r) :
    deriv (deriv (quadratic g)) r =
      2 * g r + 4 * r * deriv g r + r ^ 2 * deriv (deriv g) r := by
  have he : deriv (quadratic g) =ᶠ[𝓝 r] fun s => 2 * s * g s + s ^ 2 * deriv g s := by
    filter_upwards [isOpen_Ioi.eventually_mem hr] with s hs using quadratic_deriv hg hs
  have h₁ := ((hasDerivAt_const r 2).fun_mul (hasDerivAt_id' r)).fun_mul (hg.has hr)
  have h₂ := ((hasDerivAt_id' r).fun_pow 2).fun_mul (hg.next.has hr)
  rw [he.deriv_eq, (h₁.fun_add h₂).deriv]
  norm_num
  ring

theorem shifted_eq (hg : Smooth g) (hr : 0 < r) (ℓ : ℝ) :
    radial ℓ (quadratic g) =ᶠ[𝓝 r] shifted ℓ g := by
  filter_upwards [isOpen_Ioi.eventually_mem hr] with s hs
  change 0 < s at hs
  unfold radial drift shifted
  rw [quadratic_deriv_two hg hs, quadratic_deriv hg hs]
  unfold quadratic
  field_simp
  ring

theorem slope_eq (hg : Poly g) (hr : 0 < r) (γ : ℝ) :
    deriv (twist γ (quadratic g)) r = r ^ (γ / 2) * r * slope γ g r := by
  rw [twist_deriv hg.quad.smooth hr, quadratic_deriv hg.smooth hr]
  unfold quadratic slope
  field_simp
  ring

theorem half_power (hr : 0 < r) (γ : ℝ) (n : ℕ) :
    r ^ (γ + (n : ℝ)) = (r ^ (γ / 2)) ^ 2 * r ^ n := by
  rw [Real.rpow_add hr, Real.rpow_natCast, sq, ← Real.rpow_add hr]
  ring_nf

def lowerPoly (γ : ℝ) (g : ℝ → ℝ) (r : ℝ) :=
  2 * slope γ g r ^ 2 + 1 / 4 * r ^ 2 * g r ^ 2

theorem lower_envelope (hg : Poly g) (hr : 0 < r) (γ : ℝ) :
    lower (twist γ (quadratic g)) r = envelope (γ + 4) (lowerPoly γ g) r := by
  have he := half_power hr γ 4
  norm_num at he
  unfold lower envelope lowerPoly weight
  rw [he, slope_eq hg hr]
  unfold twist quadratic
  ring

theorem lower_integrable (hg : Poly g) (hγ : -3 < γ) :
    IntegrableOn (lower (twist γ (quadratic g))) (Ioi 0) := by
  have hq : Poly (lowerPoly γ g) :=
    ((Poly.const 2).mul ((hg.sl γ).pow 2)).add
      (((Poly.const (1 / 4)).mul (Poly.var.pow 2)).mul (hg.pow 2))
  exact (hq.integrable (s := γ + 4) (by linarith)).congr_fun
    (fun _ hr => (lower_envelope hg hr γ).symm) measurableSet_Ioi

end Fisher.GaussianMode
end FengWangKac.Boltzmann
