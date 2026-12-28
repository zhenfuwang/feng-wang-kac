import FengWangKac.LandauCutModel

/-! # Resolve the regularized matrix by the three rotation fields -/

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

theorem rot_entry (z : Velocity) (k i : Fin 3) :
    Rotation.rot k z i = cross z (basis i) k := by
  rw [← KacAngular.coordinate]
  change Rotation.rot k z i = ⟪EuclideanSpace.single i (1:ℝ),Rotation.rot k z⟫_ℝ
  simp [EuclideanSpace.inner_single_left]

theorem rot_resolve (z : Velocity) (i j : Fin 3) :
    (∑ k, Rotation.rot k z i * Rotation.rot k z j) =
      ⟪cross z (basis i),cross z (basis j)⟫_ℝ := by
  simp_rw [rot_entry]
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rfl

theorem jump_entry (ε R : ℝ) (x w : Velocity) (k i : Fin 3) :
    jumpField ε R k (w,x) i = scale ε R x w * Rotation.rot k (x-w) i := rfl

def term (ε R : ℝ) (f : Velocity → ℝ) (x : Velocity) (i j k : Fin 3) (w : Velocity) :=
  f w * jumpField ε R k (w,x) i * jumpField ε R k (w,x) j / 2

theorem resolve (he : 0 < ε) (hr : 0 < R) (f : Velocity → ℝ) (x w : Velocity)
    (i j : Fin 3) :
    (∑ k, term ε R f x i j k w) =
      size (2*R) * (3 * bernsteinCutoff R x^2 *
        (kernel ε (basis i) (basis j) (x-w) * f w)) := by
  calc
    _ = (f w * scale ε R x w ^ 2 / 2) *
        ∑ k, Rotation.rot k (x-w) i * Rotation.rot k (x-w) j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [term,jump_entry,jump_entry]
      ring
    _ = _ := by rw [rot_resolve,scale_sq he hr,kernel];ring

end Cut

end Landau

end FengWangKac
