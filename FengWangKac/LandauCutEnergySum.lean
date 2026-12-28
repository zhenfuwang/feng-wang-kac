import FengWangKac.LandauCutEnergy
import FengWangKac.HigherBernsteinIdentity
import FengWangKac.BernsteinProduct

/-! # The diffusion of finite sums and squares -/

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

private theorem D_finite {F : ι → Velocity → ℝ} (hf : ∀ i, DifferentiableAt ℝ (F i) x)
    (p : Velocity) : D p (fun y => ∑ i, F i y) x = ∑ i, D p (F i) x := by
  unfold D
  rw [fderiv_fun_sum (fun i _ => hf i)]
  simp

theorem laplacian_sum {F : ι → Velocity → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (F i))
    (S : DiffusionFrame) (x : Velocity) :
    frameLaplacian S (fun y => ∑ i, F i y) x = ∑ i, frameLaplacian S (F i) x := by
  have hp : ContDiff ℝ ∞ (fun y => ∑ i, F i y) := ContDiff.sum fun i _ => hf i
  have hq (w : Velocity) : directionalSecond (fun y => ∑ i, F i y) x w =
      ∑ i, directionalSecond (F i) x w := by
    have he : D w (fun y => ∑ i, F i y) = fun y => ∑ i, D w (F i) y :=
      funext fun y => D_finite (F := F) (fun i => (hf i).differentiable (by simp) y) w
    rw [directionalSecond_D hp, he,
      D_finite (F := fun i => D w (F i)) (fun i => (smooth_D (hf i) w).differentiable (by simp) x)]
    exact Finset.sum_congr rfl fun i _ => (directionalSecond_D (hf i) x w).symm
  simp only [frameLaplacian, hq]
  exact Finset.sum_comm

theorem laplacian_sq (hf : ContDiff ℝ ∞ f) (S : DiffusionFrame) (x : Velocity) :
    frameLaplacian S (fun y => f y ^ 2) x = 2*f x * frameLaplacian S f x +
      2 * frameQuadratic S (gradient f x) := by
  simp only [sq,frameLaplacian_mul (c2 hf) (c2 hf),frameBilinear_self]
  ring

end Cut

end Landau

end FengWangKac
