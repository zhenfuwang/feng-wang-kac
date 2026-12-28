import FengWangKac.LandauStageScore
import FengWangKac.BernsteinPropagation

/-! # Bernstein identities using the equation on a single time slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

namespace Flow

theorem log_equation (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S) (hp : ∀ x, 0 < u t x) (v : Velocity) :
    deriv (fun s => log (u s v)) t =
      frameLaplacian (σ t v) (logDensity (u t)) v +
        frameQuadratic (σ t v) (logGradient (u t) v) + 8 * π * u t v := by
  rw [((h.time t ht v).hasDerivAt.log (hp v).ne').deriv, h.equation t ht hts,
    frameLaplacian_log (h.space t ht) hp]
  have := (hp v).ne'
  field_simp

theorem bernsteinY_equation (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S) (hp : ∀ x, 0 < u t x) (U : ℝ) (v : Velocity) :
    deriv (fun s => bernsteinY U (u s) v) t -
      frameLaplacian (σ t v) (bernsteinY U (u t)) v -
      2 * frameBilinear (σ t v) (logGradient (u t) v) (gradient (bernsteinY U (u t)) v) =
      frameQuadratic (σ t v) (logGradient (u t) v) - 8 * π * u t v := by
  rw [frameLaplacian_bernsteinY, gradient_bernsteinY, frameBilinear_neg_right,
    frameBilinear_self]
  simp only [bernsteinY, deriv_const_sub, h.log_equation ht hts hp]
  ring

theorem bernsteinX_equation (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S)
    (hd : ∀ p, Differentiable ℝ (fun x => landauQuadratic (u t) x p)) (v : Velocity) :
    let p := logGradient (u t) v
    let H := logHessian (u t) v
    scoreOperator (σ t v) p (fun s => bernsteinX (u s)) t v =
      -2 * (∑ i, ‖H (σ t v i)‖ ^ 2) +
      2 * fderiv ℝ (fun x => frameHessian (σ t x) H) v p +
      2 * fderiv ℝ (fun x => landauQuadratic (u t) x p) v p +
      16 * π * u t v * ‖p‖ ^ 2 := by
  have hf : ContDiff ℝ ∞ (u t) := smooth_space h.smooth ht
  have hg : ContDiffOn ℝ ∞ (fun z : ℝ × Velocity => log (u z.1 z.2)) (Ioi 0 ×ˢ univ) :=
    h.smooth.log fun z hz => (h.pos z.1 hz.1.le z.2).ne'
  have ha (p : Velocity) : Differentiable ℝ (fun x => frameQuadratic (σ t x) p) := by
    simp_rw [h.factor t ht]
    exact hd p
  have he : deriv (fun s => bernsteinX (u s) v) t =
      2 * D (logGradient (u t) v) (fun x => deriv (fun s => log (u s x)) t) v :=
    time_squared_gradient hg ht v
  have hs := spatial_equation hf (h.pos t ht.le) ha v
  dsimp only [scoreOperator]
  rw [he]
  simp_rw [h.log_equation ht hts (h.pos t ht.le)]
  refine hs.trans ?_
  dsimp only [D]
  simp_rw [h.factor t ht]

/-- Lemma 2.3 with the exact first and second order terms of the equation. -/
theorem bernstein_identity (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S)
    (hy : ∀ x, 0 < bernsteinY U (u t) x)
    (hd : ∀ p, Differentiable ℝ (fun x => landauQuadratic (u t) x p)) (v : Velocity) :
    bernsteinOperator (σ t v) (logGradient (u t) v) (bernsteinY U (u t) v)
      (fun s => bernsteinPsi U (u s)) t v =
      bernsteinRemainder U (u t) (σ t) v (logHessian (u t) v) := by
  have hg : ContDiffOn ℝ ∞ (fun z : ℝ × Velocity => log (u z.1 z.2)) (Ioi 0 ×ˢ univ) :=
    h.smooth.log fun z hz => (h.pos z.1 hz.1.le z.2).ne'
  have hc : ContDiff ℝ ∞ (logDensity (u t)) := smooth_space hg ht
  have h2 : (1 + 1 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top)
  have hX : ContDiff ℝ (1 + 1) (bernsteinX (u t)) :=
    ((smooth_gradient hc).norm_sq ℝ).of_le h2
  have hY : ContDiff ℝ (1 + 1) (bernsteinY U (u t)) := contDiff_const.sub (hc.of_le h2)
  have dX : DifferentiableAt ℝ (fun s => bernsteinX (u s) v) t :=
    (time_gradient_diff hg ht v).hasDerivAt.norm_sq.differentiableAt
  have dY : DifferentiableAt ℝ (fun s => bernsteinY U (u s) v) t :=
    ((h.time t ht v).hasDerivAt.log (h.pos t ht.le v).ne').differentiableAt.const_sub U
  have hy' : scoreOperator (σ t v) (logGradient (u t) v)
      (fun s => bernsteinY U (u s)) t v =
      frameQuadratic (σ t v) (logGradient (u t) v) - 8 * π * u t v :=
    h.bernsteinY_equation ht hts (h.pos t ht.le) U v
  rw [bernstein_quotient hX hY dX dY hy, h.bernsteinX_equation ht hts hd v, hy',
    h.factor t ht, mul_comm (bernsteinPsi U (u t) v), bernsteinRemainder]

theorem bernstein_inequality (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S) (hb : BernsteinGaussianBounds U C c (u t)) (v : Velocity) :
    bernsteinOperator (σ t v) (logGradient (u t) v) (bernsteinY U (u t) v)
      (fun s => bernsteinPsi U (u s)) t v ≤
      frameQuadratic (σ t v) (logGradient (u t) v) / bernsteinY U (u t) v *
        (C + C * √(bernsteinPsi U (u t) v) - bernsteinPsi U (u t) v) := by
  rw [h.bernstein_identity ht hts (fun x => zero_lt_one.trans_le (hb.one_le x))
    hb.differentiable v]
  have hf : ContDiff ℝ ∞ (u t) := Bernstein.smooth_space h.smooth ht
  exact hb.frame_remainder v _ (logHessian_symmetric hf (h.pos t ht.le) v) (σ t) (h.factor t ht)

end Flow

end Stage

end Landau

end FengWangKac
