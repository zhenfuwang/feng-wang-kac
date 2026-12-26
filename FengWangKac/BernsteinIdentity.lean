import FengWangKac.BernsteinSpace
import FengWangKac.BernsteinDerivative
import FengWangKac.LandauDerivativeBernsteinRemainder

/-!
# Bernstein identity for the classical Landau equation

Lemma 2.3 of Feng and Wang. The logarithmic equation is differentiated
in the direction of the score. Commutation of third derivatives gives
the Hessian dissipation, and the quotient rule supplies the correction
to the drift. Differentiability is needed only for the quadratic form
of the diffusion matrix with a fixed vector argument.
-/

noncomputable section
open Real Set
open scoped InnerProductSpace ContDiff

namespace FengWangKac
open Bernstein

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {t U : ℝ}

theorem logHessian_symmetric {f : Velocity → ℝ} (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x)
    (v x y : Velocity) : ⟪logHessian f v x,y⟫_ℝ = ⟪logHessian f v y,x⟫_ℝ :=
  hessian_symmetric (hf.log fun x => (hp x).ne') v x y

namespace IsClassicalLandauSolution

theorem bernsteinX_equation (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v) (ht : 0 < t)
    (hd : ∀ p, Differentiable ℝ (fun x => landauQuadratic (u t) x p)) (v : Velocity) :
    let p := logGradient (u t) v
    let H := logHessian (u t) v
    scoreOperator (σ t v) p (fun s => bernsteinX (u s)) t v =
      -2 * (∑ i, ‖H (σ t v i)‖ ^ 2) +
      2 * fderiv ℝ (fun x => frameHessian (σ t x) H) v p +
      2 * fderiv ℝ (fun x => landauQuadratic (u t) x p) v p +
      16 * π * u t v * ‖p‖ ^ 2 := by
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hu ht
  have hg : ContDiffOn ℝ ∞ (fun z : ℝ × Velocity => log (u z.1 z.2)) (Ioi 0 ×ˢ univ) :=
    hu.log fun z hz => (hp z.1 hz.1 z.2).ne'
  have ha (p : Velocity) : Differentiable ℝ (fun x => frameQuadratic (σ t x) p) := by
    simp_rw [h.factor t ht]
    exact hd p
  have he : deriv (fun s => bernsteinX (u s) v) t =
      2 * D (logGradient (u t) v) (fun x => deriv (fun s => log (u s x)) t) v :=
    time_squared_gradient hg ht v
  have hs := spatial_equation hf (hp t ht) ha v
  dsimp only [scoreOperator]
  rw [he]
  simp_rw [h.log_equation ht (hp t ht)]
  refine hs.trans ?_
  dsimp only [D]
  simp_rw [h.factor t ht]

/-- Lemma 2.3 with the exact first and second order terms of the equation. -/
theorem bernstein_identity (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v) (ht : 0 < t)
    (hy : ∀ x, 0 < bernsteinY U (u t) x)
    (hd : ∀ p, Differentiable ℝ (fun x => landauQuadratic (u t) x p)) (v : Velocity) :
    bernsteinOperator (σ t v) (logGradient (u t) v) (bernsteinY U (u t) v)
      (fun s => bernsteinPsi U (u s)) t v =
      bernsteinRemainder U (u t) (σ t) v (logHessian (u t) v) := by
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
  rw [bernstein_quotient hX hY dX dY hy, h.bernsteinX_equation hu hp ht hd v, hy',
    h.factor t ht, mul_comm (bernsteinPsi U (u t) v), bernsteinRemainder]

end IsClassicalLandauSolution
end FengWangKac
