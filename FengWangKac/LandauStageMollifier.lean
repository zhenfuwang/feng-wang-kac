import FengWangKac.LandauStageCurvature

/-! # Hessian energy inside the initial cutoff -/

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

open SmoothProfile

theorem germ (he : f =ᶠ[𝓝 x] g) (I : Word) :
    partialD I f =ᶠ[𝓝 x] partialD I g := by
  induction I with
  | nil => exact he
  | cons i I ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    simp only [cons,D,hy]

theorem square_germ (he : f =ᶠ[𝓝 x] g) (n : ℕ) :
    orderedSquare n f x = orderedSquare n g x :=
  Finset.sum_congr rfl fun I _ => congrArg (fun r : ℝ => r^2) (germ he (List.ofFn I)).eq_of_nhds

theorem curvature_word (hf : ContDiff ℝ ∞ f) (h : ‖fderiv ℝ (gradient f) x‖ ≤ C)
    (hi : I.length = 2) : |partialD I f x| ≤ C := by
  match I with
  | [i,j] =>
    have he : D (basis j) f = fun y => ⟪gradient f y,basis j⟫_ℝ :=
      funext fun y => (gradient_inner _ _ _).symm
    rw [cons,cons,nil,he,D_inner_const ((smooth_gradient hf).differentiable (by simp) x)]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_basis,mul_one,D]
    exact ((fderiv ℝ (gradient f) x).le_opNorm _).trans
      (by rw [norm_basis,mul_one]; exact h)
  | [] | [_] | _::_::_::_ => simp at hi

theorem square_curvature (hf : ContDiff ℝ ∞ f) (h : ‖fderiv ℝ (gradient f) x‖ ≤ C) :
    orderedSquare 2 f x ≤ 9*C^2 := by
  have hs := square_bound (n := 2) (m₀ := 0) (A := C) (f := f) (x := x)
    (fun _ hi => by simpa [weight] using curvature_word hf h hi)
  norm_num [weight] at hs
  exact hs

theorem cutoff_germ (hn : ‖x‖ < extent n) :
    initial n f =ᶠ[𝓝 x] average n f := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hn)] with y hy
  rw [initial,bernsteinCutoff_one (extent_pos _) hy.le,one_mul]

end Stage

end Landau

end FengWangKac
