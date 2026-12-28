import FengWangKac.LandauCutLocalProduct

/-! # The diffusion of a localized tensor norm -/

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

theorem Localizer.sum (hl : Localizer K δ S ψ x)
    (hp : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ψ x * frameLaplacian S (orderedSquare n f) x ≤
      frameLaplacian S (fun y => ψ y * orderedSquare n f y) x +
      9*K*δ*orderedSquare n f x + ψ x/2 * energy n S f x := by
  let F := fun I : Fin n → Fin 3 => fun y => orderedD I f y ^ 2
  have h (I : Fin n → Fin 3) : ContDiff ℝ ∞ (F I) := (orderedD_smooth hf I).pow 2
  have he : (fun y => ψ y * orderedSquare n f y) =
      fun y => ∑ I : Fin n → Fin 3, ψ y * F I y := by
    funext y
    rw [orderedSquare,Finset.mul_sum]
  rw [he,laplacian_sum (F := fun I y => ψ y * F I y) (fun I => hp.mul (h I)),
    show orderedSquare n f = fun y => ∑ I, F I y from rfl,laplacian_sum h]
  simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun I _ => hl.component hp (orderedD_smooth hf I)

end Cut

end Landau

end FengWangKac
