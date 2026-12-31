import FengWangKac.BoltzmannHSLiProfiles

/-! # The threshold for Gaussian radial production of polynomial tests -/

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.GaussianMode

variable {f g h x z : ℝ → ℝ} {a b c d k m p r s γ ℓ : ℝ}


/-- Multiplication by the radial Gaussian Jacobian cancels the worst
inverse square in the second application of the operator. -/
def productionPoly (ℓ c d : ℝ) (g : ℝ → ℝ) (r : ℝ) :=
  g r * ((ℓ + c * r ^ 2) * shifted ℓ g r +
    (r ^ 3 - 2 * r) * deriv (shifted ℓ g) r -
    r ^ 2 * deriv (deriv (shifted ℓ g)) r + d * r ^ 4 * g r)

theorem production_envelope (hg : Poly g) (hr : 0 < r) (γ ℓ c d : ℝ) :
    production γ ℓ c d (quadratic g) r =
      envelope (γ + 2) (productionPoly ℓ c d g) r := by
  have he := shifted_eq hg.smooth hr ℓ
  have hw : r ^ (γ + 2) = r ^ γ * r ^ 2 := by
    rw [Real.rpow_add hr, Real.rpow_two]
  unfold production productionPoly envelope weight
  rw [hw, radial, he.deriv.deriv_eq, he.deriv_eq, he.eq_of_nhds]
  unfold quadratic drift
  field_simp
  ring

theorem production_integrable (hg : Poly g) (hγ : -3 < γ) (ℓ c d : ℝ) :
    IntegrableOn (production γ ℓ c d (quadratic g)) (Ioi 0) := by
  have hs := hg.shift ℓ
  have ht := Poly.var.pow 2
  have h₁ := ((Poly.const ℓ).add ((Poly.const c).mul ht)).mul hs
  have h₂ := ((Poly.var.pow 3).sub ((Poly.const 2).mul Poly.var)).mul hs.next
  have h₃ := ht.mul hs.next.next
  have h₄ := ((Poly.const d).mul (Poly.var.pow 4)).mul hg
  have hq : Poly (productionPoly ℓ c d g) := hg.mul (((h₁.add h₂).sub h₃).add h₄)
  exact (hq.integrable (s := γ + 2) (by linarith)).congr_fun
    (fun _ hr => (production_envelope hg hr γ ℓ c d).symm) measurableSet_Ioi

end Fisher.GaussianMode
end FengWangKac.Boltzmann
