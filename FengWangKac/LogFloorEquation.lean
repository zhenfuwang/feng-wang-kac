import FengWangKac.LogFloorRemainder

/-!
# Parabolic inequality for the logarithmic denominator squared
-/

noncomputable section
open Real Set
open scoped InnerProductSpace ContDiff

namespace FengWangKac
open Bernstein

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {t U C c M R : ℝ}

theorem IsClassicalLandauSolution.doubleLogScore_inequality (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v) (ht : 0 < t)
    (hy : ∀ x, 2 ≤ bernsteinY U (u t) x) (ha : LandauAnisotropicBounds (u t) C c)
    (hR : 0 < R) (hw : ∀ v, u t v * bracket v ^ 3 ≤ R)
    (hM₁ : 12 * C ^ 2 / c ^ 2 + 32 * π * R / c ≤ M) (hM₂ : 2 * C / c ≤ M)
    (v : Velocity) :
    bernsteinOperator (σ t v) (logGradient (u t) v) (bernsteinY U (u t) v / 2)
      (fun s => doubleLogScore U (u s)) t v ≤
      frameQuadratic (σ t v) (logGradient (u t) v) / bernsteinY U (u t) v *
        (M + M * √(doubleLogScore U (u t) v) - doubleLogScore U (u t) v) := by
  have hg : ContDiffOn ℝ ∞ (fun z : ℝ × Velocity => log (u z.1 z.2)) (Ioi 0 ×ˢ univ) :=
    hu.log fun z hz => (hp z.1 hz.1 z.2).ne'
  have hc : ContDiff ℝ ∞ (logDensity (u t)) := smooth_space hg ht
  have h2 : (1 + 1 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top)
  have hX : ContDiff ℝ (1 + 1) (bernsteinX (u t)) :=
    ((smooth_gradient hc).norm_sq ℝ).of_le h2
  have hY : ContDiff ℝ (1 + 1) (bernsteinY U (u t)) := contDiff_const.sub (hc.of_le h2)
  have dX : DifferentiableAt ℝ (fun s => bernsteinX (u s) v) t :=
    (time_gradient_diff hg ht v).hasDerivAt.norm_sq.differentiableAt
  have dY : DifferentiableAt ℝ (fun s => bernsteinY U (u s) v) t :=
    ((h.time t ht v).hasDerivAt.log (hp t ht v).ne').differentiableAt.const_sub U
  have hy' : scoreOperator (σ t v) (logGradient (u t) v)
      (fun s => bernsteinY U (u s)) t v =
      frameQuadratic (σ t v) (logGradient (u t) v) - 8 * π * u t v :=
    h.bernsteinY_equation ht (hp t ht) U v
  rw [doubleLogScore_quotient hX hY dX dY (fun x => zero_lt_two.trans_le (hy x)),
    h.bernsteinX_equation hu hp ht ha.differentiable v, hy',h.factor t ht]
  exact ha.double_log_remainder v (hp t ht v).le (hy v) hR (hw v) hM₁ hM₂ _
    (logHessian_symmetric (smooth_space hu ht) (hp t ht) v) (σ t) (h.factor t ht)

end FengWangKac
