import FengWangKac.LandauCutEnergySum

/-! # The exact energy identity for each spatial derivative order -/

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

def defect (n : ℕ) (S : DiffusionFrame) (α : ℝ) (f g : Velocity → ℝ) (x : Velocity) :=
  ∑ I : Fin n → Fin 3, 2*orderedD I f x *
    (orderedD I g x - α^2 * frameLaplacian S (orderedD I f) x)

theorem squareRate_eq (hf : ContDiff ℝ ∞ f) (S : DiffusionFrame) (α : ℝ)
    (g : Velocity → ℝ) (n : ℕ) (x : Velocity) :
    squareRate n f g x = α^2 * frameLaplacian S (orderedSquare n f) x +
      defect n S α f g x - 2*α^2 * energy n S f x := by
  have h : orderedSquare n f = fun y => ∑ I : Fin n → Fin 3, orderedD I f y ^ 2 := rfl
  rw [h,laplacian_sum (F := fun I : Fin n → Fin 3 => fun y => orderedD I f y ^ 2)
    (fun I => (orderedD_smooth hf I).pow 2)]
  unfold squareRate energy defect
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [laplacian_sq (orderedD_smooth hf I)]
  ring

end Cut

end Landau

end FengWangKac
