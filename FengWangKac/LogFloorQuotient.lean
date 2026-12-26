import FengWangKac.BernsteinIdentity

/-!
# A squared denominator for obtaining the local lower bound

The additional power of the logarithmic denominator makes the
localization argument independent of a lower Gaussian envelope.
-/

noncomputable section
open Real Filter
open scoped InnerProductSpace ContDiff Topology

namespace FengWangKac

def doubleLogScore (U : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  bernsteinX f v / (bernsteinY U f v) ^ 2

variable {u : ℝ → Velocity → ℝ} {U t : ℝ} {v : Velocity}

theorem doubleLogScore_quotient (hX : ContDiff ℝ (1 + 1) (bernsteinX (u t)))
    (hY : ContDiff ℝ (1 + 1) (bernsteinY U (u t)))
    (dX : DifferentiableAt ℝ (fun s => bernsteinX (u s) v) t)
    (dY : DifferentiableAt ℝ (fun s => bernsteinY U (u s) v) t)
    (hy : ∀ x, 0 < bernsteinY U (u t) x) (S : DiffusionFrame) :
    let p := logGradient (u t) v
    let Y := bernsteinY U (u t) v
    bernsteinOperator S p (Y / 2) (fun s => doubleLogScore U (u s)) t v =
      (scoreOperator S p (fun s => bernsteinX (u s)) t v - doubleLogScore U (u t) v *
        (2 * Y * scoreOperator S p (fun s => bernsteinY U (u s)) t v -
        2 * frameQuadratic S p)) / Y ^ 2 := by
  let Ψ (s : ℝ) := doubleLogScore U (u s)
  let Y (s : ℝ) := bernsteinY U (u s)
  let W (s : ℝ) (x : Velocity) := Y s x * Y s x
  let p := logGradient (u t) v
  have hΨ : ContDiff ℝ (1 + 1) (Ψ t) := hX.div (hY.pow 2) fun x => pow_ne_zero _ (hy x).ne'
  have hΨt : DifferentiableAt ℝ (fun s => Ψ s v) t :=
    dX.div (dY.pow 2) (pow_ne_zero _ (hy v).ne')
  have h1 : (fun x => Ψ t x * W t x) = bernsteinX (u t) := by
    funext x
    unfold W Y Ψ doubleLogScore
    rw [← sq,div_mul_cancel₀ _ (pow_ne_zero _ (hy x).ne')]
  have h2 : (fun s => Ψ s v * W s v) =ᶠ[𝓝 t] (fun s => bernsteinX (u s) v) := by
    filter_upwards [dY.continuousAt.eventually_ne (hy v).ne'] with s hs
    unfold W Y Ψ doubleLogScore
    rw [← sq,div_mul_cancel₀ _ (pow_ne_zero _ hs)]
  have h3 : scoreOperator S p (fun s x => Ψ s x * W s x) t v =
      scoreOperator S p (fun s => bernsteinX (u s)) t v := by
    unfold scoreOperator
    simp only [h1, h2.deriv_eq]
  have hm := scoreOperator_mul (f := Ψ) (g := W) hΨ (hY.mul hY) hΨt (dY.mul dY) S p
  have hw := scoreOperator_mul (f := Y) (g := Y) hY hY dY dY S p
  have he : gradient (Y t) v = -p := gradient_bernsteinY U (u t) v
  have he' : frameBilinear S (-p) (-p) = frameQuadratic S p := by
    simp only [frameBilinear,frameQuadratic,inner_neg_left,neg_mul_neg,sq]
  have hd := hY.differentiable (by simp) v
  rw [he,he'] at hw
  rw [h3, show scoreOperator S p W t v = _ from hw,
    show frameBilinear S (gradient (Ψ t) v) (gradient (W t) v) = _ from
      frameBilinear_gradient_mul hd hd S (gradient (Ψ t) v),
    gradient_bernsteinY, frameBilinear_neg_right, frameBilinear_comm S (gradient (Ψ t) v)] at hm
  dsimp only
  rw [show logGradient (u t) v = p from rfl, hm]
  unfold bernsteinOperator scoreOperator W Ψ Y p
  have := (hy v).ne'
  field_simp
  ring

end FengWangKac
