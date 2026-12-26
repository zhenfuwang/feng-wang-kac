import FengWangKac.BernsteinLog

/-!
# The quotient calculation in Lemma 2.3

We apply the product rule to the identity X = Ψ Y. The computation
requires the denominator to be nonzero on the spatial slice and at
nearby times at the evaluation point.
-/

noncomputable section
open Real Filter
open scoped InnerProductSpace ContDiff Topology

namespace FengWangKac

def bernsteinX (f : Velocity → ℝ) (v : Velocity) := ‖logGradient f v‖ ^ 2

/-- Parabolic operator before the quotient correction to the drift. -/
def scoreOperator (S : DiffusionFrame) (p : Velocity) (g : ℝ → Velocity → ℝ)
    (t : ℝ) (v : Velocity) :=
  deriv (fun s => g s v) t - frameLaplacian S (g t) v -
    2 * frameBilinear S p (gradient (g t) v)

variable {u : ℝ → Velocity → ℝ} {U t : ℝ} {v : Velocity}

theorem scoreOperator_mul {f g : ℝ → Velocity → ℝ}
    (hf : ContDiff ℝ (1 + 1) (f t)) (hg : ContDiff ℝ (1 + 1) (g t))
    (df : DifferentiableAt ℝ (fun s => f s v) t) (dg : DifferentiableAt ℝ (fun s => g s v) t)
    (S : DiffusionFrame) (p : Velocity) :
    scoreOperator S p (fun t x => f t x * g t x) t v =
      f t v * scoreOperator S p g t v + g t v * scoreOperator S p f t v -
        2 * frameBilinear S (gradient (f t) v) (gradient (g t) v) := by
  unfold scoreOperator
  rw [deriv_fun_mul df dg, frameLaplacian_mul hf hg,
    frameBilinear_gradient_mul (hf.differentiable (by simp) v) (hg.differentiable (by simp) v)]
  ring

theorem bernstein_quotient (hX : ContDiff ℝ (1 + 1) (bernsteinX (u t)))
    (hY : ContDiff ℝ (1 + 1) (bernsteinY U (u t)))
    (dX : DifferentiableAt ℝ (fun s => bernsteinX (u s) v) t)
    (dY : DifferentiableAt ℝ (fun s => bernsteinY U (u s) v) t)
    (hy : ∀ x, 0 < bernsteinY U (u t) x) (S : DiffusionFrame) :
    bernsteinOperator S (logGradient (u t) v) (bernsteinY U (u t) v)
      (fun s => bernsteinPsi U (u s)) t v =
      (scoreOperator S (logGradient (u t) v) (fun s => bernsteinX (u s)) t v -
       bernsteinPsi U (u t) v *
         scoreOperator S (logGradient (u t) v) (fun s => bernsteinY U (u s)) t v) /
        bernsteinY U (u t) v := by
  let Ψ (s : ℝ) := bernsteinPsi U (u s)
  let Y (s : ℝ) := bernsteinY U (u s)
  have hΨ : ContDiff ℝ (1 + 1) (Ψ t) := hX.div hY fun x => (hy x).ne'
  have hΨt : DifferentiableAt ℝ (fun s => Ψ s v) t := dX.div dY (hy v).ne'
  have h1 : (fun x => Ψ t x * Y t x) = bernsteinX (u t) :=
    funext fun x => div_mul_cancel₀ _ (hy x).ne'
  have h2 : (fun s => Ψ s v * Y s v) =ᶠ[𝓝 t] (fun s => bernsteinX (u s) v) := by
    filter_upwards [dY.continuousAt.eventually_ne (hy v).ne'] with s hs
    exact div_mul_cancel₀ _ hs
  have h3 : scoreOperator S (logGradient (u t) v) (fun s x => Ψ s x * Y s x) t v =
      scoreOperator S (logGradient (u t) v) (fun s => bernsteinX (u s)) t v := by
    unfold scoreOperator
    simp only [h1, h2.deriv_eq]
  have hm := scoreOperator_mul (f := Ψ) (g := Y) hΨ hY hΨt dY S (logGradient (u t) v)
  rw [h3, show gradient (Y t) v = _ from gradient_bernsteinY U (u t) v,
    frameBilinear_neg_right, frameBilinear_comm S (gradient (Ψ t) v)] at hm
  rw [hm]
  unfold bernsteinOperator scoreOperator Ψ Y
  have := (hy v).ne'
  field_simp
  ring

end FengWangKac
