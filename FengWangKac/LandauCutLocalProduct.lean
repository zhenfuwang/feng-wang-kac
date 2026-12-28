import FengWangKac.LandauCutPropagation

/-! # Absorbing spatial cutoff gradients in the energy of each component -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

structure Localizer (K δ : ℝ) (S : DiffusionFrame) (ψ : Velocity → ℝ) (x : Velocity) : Prop where
  pos : 0 < ψ x
  le : ψ x ≤ δ
  laplace : |frameLaplacian S ψ x| ≤ K*δ
  square : frameQuadratic S (gradient ψ x) ≤ K*δ*ψ x

theorem frame_young (S : DiffusionFrame) (p q : Velocity) (A d : ℝ) :
    -(4*d*frameBilinear S p q)*A ≤ 8*d^2*frameQuadratic S p + A^2/2*frameQuadratic S q := by
  simp only [frameBilinear,frameQuadratic,Finset.mul_sum,← Finset.sum_neg_distrib,
    Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [sq_nonneg (4*d*⟪p,S i⟫_ℝ+A*⟪q,S i⟫_ℝ)]

theorem Localizer.component (hl : Localizer K δ S ψ x)
    (hp : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f) :
    ψ x * frameLaplacian S (fun y => f y^2) x ≤
      frameLaplacian S (fun y => ψ y * f y^2) x +
      9*K*δ*f x^2 + ψ x/2 * frameQuadratic S (gradient f x) := by
  have hd := hf.differentiable (by simp) x
  rw [frameLaplacian_mul (c2 hp) (c2 (hf.pow 2)),
    show (fun y => f y ^ 2) = fun y => f y * f y by funext y; rw [sq],
    frameBilinear_gradient_mul hd hd]
  have h : -(4*f x*frameBilinear S (gradient ψ x) (gradient f x)) ≤
      8*f x^2*(K*δ) + ψ x/2 * frameQuadratic S (gradient f x) := by
    apply le_of_mul_le_mul_right _ hl.pos
    refine (frame_young _ _ _ _ _).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hl.square (show 0 ≤ 8*f x^2 by positivity)]
  linarith only [h,mul_le_mul_of_nonneg_left (abs_le.mp hl.laplace).1 (sq_nonneg (f x))]

end Cut

end Landau

end FengWangKac
