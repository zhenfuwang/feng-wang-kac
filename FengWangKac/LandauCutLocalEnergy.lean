import FengWangKac.LandauCutLocalSum

/-! # The weighted energy inequality on the support of a localizer -/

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

theorem Dissipates.localize (hd : Dissipates n m₀ C 1 S f g x)
    (hC : 0 < C) (hl : Localizer K δ S ψ x) (hK : 0 < K)
    (hp : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f) :
    ψ x * squareRate n f g x ≤ frameLaplacian S (fun y => ψ y * orderedSquare n f y) x +
      (C + 9*K)*δ*(orderedSquare n f x + weight m₀ x^2) - ψ x/2 * energy n S f x := by
  unfold Dissipates at hd
  rw [one_pow,one_mul,one_mul] at hd
  have h : 0 < δ := hl.pos.trans_le hl.le
  have h₁ := mul_le_mul_of_nonneg_left hd hl.pos.le
  have h₂ := mul_le_mul_of_nonneg_right hl.le (mul_nonneg hC.le
    (add_nonneg (square_nonneg n f x) (sq_nonneg (weight m₀ x))))
  have h₃ : 0 ≤ K*δ*weight m₀ x^2 := by positivity
  linarith only [h₁,h₂,h₃,hl.sum hp hf n]

end Cut

end Landau

end FengWangKac
