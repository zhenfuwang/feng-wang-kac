import FengWangKac.LandauCutBalance

/-! # The two-order Bernstein quantity and its spatial Laplacian -/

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

def blend (n : ℕ) (r d t : ℝ) (f : Velocity → ℝ) (x : Velocity) :=
  t * (topCutoff r x * orderedSquare (n+1) f x) + d * (bernsteinCutoff r x * orderedSquare n f x)

def blendRate (n : ℕ) (r d t : ℝ) (f g : Velocity → ℝ) (x : Velocity) :=
  topCutoff r x * orderedSquare (n+1) f x + t * (topCutoff r x * squareRate (n+1) f g x) +
    d * (bernsteinCutoff r x * squareRate n f g x)

theorem blend_nonneg (n : ℕ) (hd : 0 ≤ d) (ht : 0 ≤ t) (r : ℝ) (f : Velocity → ℝ)
    (x : Velocity) : 0 ≤ blend n r d t f x := by
  have ha := (bernsteinCutoff_range r x).1
  have h₁ := square_nonneg n f x
  have h₂ := square_nonneg (n+1) f x
  unfold blend topCutoff
  positivity

theorem blend_positive (hh : 0 < blend n r d t f x) : 0 < bernsteinCutoff r x := by
  refine ((bernsteinCutoff_range r x).1).lt_of_ne ?_
  intro he
  simp [blend,top_contact he.symm,he.symm] at hh

theorem blend_smooth (hf : ContDiff ℝ ∞ f) (n : ℕ) (r d t : ℝ) :
    ContDiff ℝ ∞ (blend n r d t f) :=
  (contDiff_const.mul ((top_smooth _).mul (square_smooth _ hf))).add
    (contDiff_const.mul ((bernsteinCutoff_smooth _).mul (square_smooth _ hf)))

theorem blend_laplace (hf : ContDiff ℝ ∞ f) (n : ℕ) (r d t : ℝ) (x : Velocity)
    (S : DiffusionFrame) :
    frameLaplacian S (blend n r d t f) x =
      t * frameLaplacian S (fun y => topCutoff r y * orderedSquare (n+1) f y) x +
      d * frameLaplacian S (fun y => bernsteinCutoff r y * orderedSquare n f y) x := by
  have hi := c2 ((top_smooth r).mul (square_smooth (n+1) hf))
  have hj := c2 ((bernsteinCutoff_smooth r).mul (square_smooth n hf))
  unfold blend
  rw [laplacian_add (contDiff_const.mul hi) (contDiff_const.mul hj),laplacian_scale hi,
    laplacian_scale hj]

end Cut

end Landau

end FengWangKac
