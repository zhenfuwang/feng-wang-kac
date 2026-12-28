import FengWangKac.LandauCutResolution

/-! # Recover Lebesgue convolution from the jump covariance -/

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

def bilinear (ε : ℝ) (f : Velocity → ℝ) (x p q : Velocity) :=
  ∫ w, kernel ε p q (x-w) * f w

def contraction (ε : ℝ) (f g : Velocity → ℝ) (x : Velocity) :=
  ∑ i, ∑ j, bilinear ε f x (basis i) (basis j) * partialD [i,j] g x

def rhs (ε R : ℝ) (f : Velocity → ℝ) (x : Velocity) :=
  bernsteinCutoff R x ^ 2 * (contraction ε f f x + 8*π*f x^2)

theorem term_int (he : 0 < ε) (hr : 0 < R) (hf : ContDiff ℝ ∞ f)
    (x : Velocity) (i j k : Fin 3) :
    Integrable (term ε R f x i j k) (model he hr).law.measure := by
  have hv := (jump_smooth he hr k).continuous.comp
    (continuous_id.prodMk (continuous_const (y := x)))
  exact (model he hr).law.integrable
    (((hf.continuous.mul ((EuclideanSpace.proj i).continuous.comp hv)).mul
      ((EuclideanSpace.proj j).continuous.comp hv)).div_const _)

theorem covariance (he : 0 < ε) (hr : 0 < R) (hf : ContDiff ℝ ∞ f)
    (hs : Supported f (2*R)) (x : Velocity) (i j : Fin 3) :
    (∑ k, ∫ w, term ε R f x i j k w ∂(model he hr).law.measure) =
      3 * bernsteinCutoff R x^2 * bilinear ε f x (basis i) (basis j) := by
  rw [← integral_finset_sum _ (fun k _ => term_int he hr hf x i j k)]
  simp_rw [resolve he hr]
  let g := fun w => 3 * bernsteinCutoff R x^2 * (kernel ε (basis i) (basis j) (x-w) * f w)
  have hg : Supported g (2*R) := by
    intro w hw
    simp [g,hs w hw]
  exact (law_full (by positivity) hg).trans (integral_const_mul _ _)

end Cut

end Landau

end FengWangKac
