import FengWangKac.LandauCutLocalWeights

/-! # Squaring the upper cutoff to cover the loss of ellipticity -/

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

theorem frame_gradient_sq (hp : ContDiff ℝ ∞ ψ) (x : Velocity) (S : DiffusionFrame) :
    frameQuadratic S (gradient (fun y => ψ y^2) x) =
      4*ψ x^2*frameQuadratic S (gradient ψ x) := by
  have hd := hp.differentiable (by simp) x
  rw [show (fun y => ψ y ^ 2) = fun y => ψ y * ψ y by funext y; rw [sq],
    velocity_gradient_mul hd hd]
  simp only [frameQuadratic,inner_add_left,real_inner_smul_left,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Localizer.pow (h : Localizer K δ S ψ x) (hp : ContDiff ℝ ∞ ψ) :
    Localizer (4*K) (ψ x*δ) S (fun y => ψ y ^ 2) x := by
  have hh := h.pos
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [sq]
    exact mul_le_mul_of_nonneg_left h.le hh.le
  · rw [laplacian_sq hp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*ψ x),
      abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (frameQuadratic_nonneg _ _))]
    linarith only [mul_le_mul_of_nonneg_left h.laplace hh.le,h.square]
  · rw [frame_gradient_sq hp]
    exact (mul_le_mul_of_nonneg_left h.square (by positivity : 0 ≤ 4*ψ x^2)).trans_eq (by ring)

theorem Localizer.mono (h : Localizer K δ S ψ x) (hk : K ≤ C) :
    Localizer C δ S ψ x := by
  have hd := h.pos.le.trans h.le
  have hm := mul_le_mul_of_nonneg_right hk hd
  exact ⟨h.pos,h.le,h.laplace.trans hm,h.square.trans
    (mul_le_mul_of_nonneg_right hm h.pos.le)⟩

end Cut

end Landau

end FengWangKac
